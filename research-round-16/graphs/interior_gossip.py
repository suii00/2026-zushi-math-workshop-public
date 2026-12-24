"""Near the interior of a dyadic interval, build a schedule with polylogarithmic loss."""
import argparse
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from math import ceil, floor

from balanced_gossip import upper
from gossip_bounds import check_schedule


def bins(n, rho):
    """At each scale but the top, leave B or B+1 equal groups, matching parity."""
    base = ceil(2 / min(rho, 1-rho))
    counts = []
    rest = n
    while rest > 2*base+1:
        count = base + (rest-base) % 2
        counts.append(count)
        rest = (rest-count)//2
    counts.append(rest)
    assert sum(c << j for j,c in enumerate(counts)) == n
    return counts


def cells(cuts):
    endpoints = sorted(set(cuts) | {F(0), F(1)})
    return [(a,b-a) for a,b in zip(endpoints,endpoints[1:])]


def mixture(counts, rho):
    groups = []
    levels = []
    for j,count in enumerate(counts):
        levels.append(list(range(len(groups),len(groups)+count)))
        groups.extend([1 << j]*count)
    prefix = [F(0)]*(len(counts)+1)
    for j in reversed(range(len(counts))):
        prefix[j] = rho*counts[j] + 2*prefix[j+1]
    u_cells = cells((-h) % 1 for h in prefix)
    v_cells = cells(F(s,c) for c in set(counts) for s in range(c))
    weights = Counter()
    for u,du in u_cells:
        rounded = [floor(h+u) for h in prefix]
        chosen = [rounded[j]-2*rounded[j+1] for j in range(len(counts))]
        assert all(0 <= y <= c for y,c in zip(chosen,counts))
        for v,dv in v_cells:
            selected = frozenset(row[(floor(len(row)*v)+offset) % len(row)]
                                 for row,y in zip(levels,chosen) for offset in range(y))
            assert sum(groups[i] for i in selected) == prefix[0]
            weights[selected] += du*dv
    assert sum(weights.values()) == 1
    for i in range(len(groups)):
        assert sum(weight for subset,weight in weights.items() if i in subset) == rho
    return groups,weights


class IntegralFlow:
    """Lower-bound flow with integer supplies, using unit-capacity tree rounding edges."""
    def __init__(self):
        self.adj = []
        self.balance = []

    def node(self, supply=0):
        self.adj.append([])
        self.balance.append(supply)
        return len(self.adj)-1

    def edge(self, u, v, lo, hi):
        # A handle consists of the edge's lower bound and its reverse residual arc.
        forward = [v, hi-lo, len(self.adj[v])]
        reverse = [u, 0, len(self.adj[u])]
        self.adj[u].append(forward)
        self.adj[v].append(reverse)
        self.balance[u] -= lo
        self.balance[v] += lo
        return lo,reverse

    def round(self):
        source,sink = self.node(),self.node()
        total = 0
        for v,b in enumerate(self.balance):
            if b > 0:
                self.edge(source,v,0,b)
                total += b
            if b < 0:
                self.edge(v,sink,0,-b)
        sent = 0
        while sent < total:
            level = [-1]*len(self.adj)
            level[source] = 0
            todo = deque([source])
            while todo:
                u = todo.popleft()
                for v,cap,_ in self.adj[u]:
                    if cap and level[v] < 0:
                        level[v] = level[u]+1
                        todo.append(v)
            if level[sink] < 0:
                raise ValueError('the integer rounding flow is infeasible')
            next_edge = [0]*len(self.adj)
            def augment(u, limit):
                if u == sink:
                    return limit
                while next_edge[u] < len(self.adj[u]):
                    edge = self.adj[u][next_edge[u]]
                    v,cap,rev = edge
                    if cap and level[v] == level[u]+1:
                        pushed = augment(v,min(limit,cap))
                        if pushed:
                            edge[1] -= pushed
                            self.adj[v][rev][1] += pushed
                            return pushed
                    next_edge[u] += 1
                return 0
            while pushed := augment(source,total-sent):
                sent += pushed


def prefix_tree(depths):
    # Combine deepest slots in pairs. Every group appears exactly once.
    forest = defaultdict(list)
    for i,d in enumerate(depths):
        forest[d].append(i)
    for d in range(max(depths),0,-1):
        nodes = forest[d]
        assert len(nodes)%2 == 0
        forest[d-1].extend(zip(nodes[::2],nodes[1::2]))
    root, = forest[0]
    return root


def schedule(n):
    k = n.bit_length()-1
    d = 1 << k
    if n <= 1 or n == d:
        raise ValueError('use a nonpower of two n >= 3')
    rho = F(2*(n-d),n)
    groups,weights = mixture(bins(n,rho),rho)
    flow = IntegralFlow()
    vertices = [flow.node(w) for w in groups]
    sink = flow.node(-n)
    demand = {}
    trees = []
    ideal_calls = F(sum(w*(w.bit_length()-1) for w in groups),2)
    for t,(selected,weight) in enumerate(weights.items()):
        depths = [k-(w.bit_length()-1)+int(i in selected) for i,w in enumerate(groups)]
        tree = prefix_tree(depths)
        trees.append((tree,n*weight))
        def wire(node, parent, size):
            nonlocal ideal_calls
            if isinstance(node,int):
                demand[t,node] = flow.edge(vertices[node],parent,floor(size),ceil(size))
            else:
                here = flow.node()
                flow.edge(here,parent,floor(size),ceil(size))
                ideal_calls += size/2
                for child in node:
                    wire(child,here,size/2)
        wire(tree,sink,n*weight)
    assert ideal_calls == upper(n)
    flow.round()
    groups_left = []
    calls = []
    start = 0
    for w in groups:
        groups_left.append(list(range(start,start+w)))
        for bit in range(w.bit_length()-1):
            calls.extend((start+i,start+(i^(1<<bit))) for i in range(w) if not i & (1<<bit))
        start += w
    for t,(tree,root_size) in enumerate(trees):
        def assemble(node, ideal):
            if isinstance(node,int):
                lo,reverse = demand[t,node]
                pool = [groups_left[node].pop() for _ in range(lo+reverse[1])]
            else:
                left,right = (assemble(child,ideal/2) for child in node)
                assert min(len(left),len(right)) >= floor(ideal/2)
                calls.extend(zip(left,right))
                pool = left+right
            assert floor(ideal) <= len(pool) <= ceil(ideal)
            return pool
        assemble(tree,root_size)
    assert not any(groups_left)
    assert 0 <= upper(n)-len(calls) < len(weights)*(len(groups)-1)
    return calls,len(groups),len(weights)


def verify(n, independent):
    calls,number,trees = schedule(n)
    sources = [1 << i for i in range(n)]
    for a,b in calls:
        assert a != b and not sources[a] & sources[b]
        sources[a] = sources[b] = sources[a] | sources[b]
    assert len(set(tuple(sorted(e)) for e in calls)) == len(calls)
    reached = sum(bin(x).count("1") for x in sources)
    if independent:
        assert check_schedule(range(n),calls) == reached
    print(n,number,trees,len(calls),upper(n)-len(calls),number*trees-trees,reached,flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int,nargs='+')
    parser.add_argument('--walks',action='store_true',help='independently enumerate every increasing walk')
    args = parser.parse_args()
    print('n groups trees calls deficit proven-bound reachable-pairs')
    for n in args.n:
        verify(n,args.walks)
