"""Exhaustive small apex-cactus checks by direct game distances."""

from functools import cache
from itertools import permutations, combinations
from check_cactus_all_small import presentations
from check_small_fans import tables
from check_unicyclic_small import solve_component


def rooted_codes(n, edges):
    # Each edge is a bridge or lies on exactly one cycle. In the latter
    # case the path connecting its ends after removal is unique.
    graph = [set() for _ in range(n)]
    for u,v in edges:
        graph[u].add(v)
        graph[v].add(u)
    blocks = [[] for _ in graph]
    seen = set()
    for u,v in edges:
        if (u,v) in seen:
            continue
        parent = {u: None}
        todo = [u]
        for i in todo:
            for j in graph[i]:
                if j not in parent and (i,j)!=(u,v):
                    parent[j] = i
                    todo.append(j)
        path = [v]
        if v in parent:
            while path[-1]!=u:
                path.append(parent[path[-1]])
        else:
            path.append(u)
        for i,a in enumerate(path):
            b = path[i-1]
            seen.add(tuple(sorted((a,b))))
            blocks[a].append(path)
    assert seen==edges

    def root(a,previous):
        sons = []
        for cycle in blocks[a]:
            if cycle is previous:
                continue
            i = cycle.index(a)
            sons.append(tuple(root(b,cycle) for b in cycle[i+1:]+cycle[:i]))
        return a,tuple(sons)

    return [root(a,None) for a in range(n)]


def key(tree,colors):
    vertex,blocks = tree
    children = []
    for block in blocks:
        row = tuple(key(t,colors) for t in block)
        children.append(min(row,row[::-1]))
    return (colors>>vertex)&1,tuple(sorted(children))


@cache
def connected(n):
    # Ignore the DFS root. Keep all choices attaining the least uncolored
    # code, then minimize the colored code over precisely those choices.
    unique = {}
    for edges in presentations(n):
        trees = rooted_codes(n,edges)
        signatures = [key(t,0) for t in trees]
        canonical = min(signatures)
        if canonical not in unique:
            unique[canonical] = (edges,[t for t,s in zip(trees,signatures)
                                        if s==canonical])
    parts = []
    for edges,trees in unique.values():
        marked = set()
        # A color marks adjacency to p. Every component needs a mark.
        for colors in range(1,1<<n):
            code = min(key(t,colors) for t in trees)
            if code not in marked:
                marked.add(code)
                parts.append(tuple((i+1,j+1) for i,j in edges)
                             +tuple((0,i+1) for i in range(n) if colors>>i&1))
    return parts


def boards(n,least=(1,0),offset=0):
    # A multiset of colored connected cacti, all tied to vertex 0.
    if n==0:
        yield ()
        return
    for k in range(least[0],n+1):
        for i,edges in enumerate(connected(k)):
            if (k,i)<least:
                continue
            first = tuple((u+offset if u else 0,v+offset) for u,v in edges)
            for tail in boards(n-k,(k,i),offset+k):
                yield first+tail


def direct(n,edges):
    # Bit s means that occupation mask s is present.
    at,size,pair = tables(n)
    adj = [[] for _ in range(n)]
    independent = (1<<(1<<n))-1
    for a,b in edges:
        independent &= ~pair[a,b]
        adj[a].append(b)
        adj[b].append(a)
    alpha = max(j for j,b in enumerate(size) if b&independent)
    forced = not (independent & size[alpha] & ~at[0])
    moves = [(at[0],-1)]  # D
    for v in adj[0]:
        moves.extend(((at[0]&at[v],-1-(1<<v)),    # U
                      (at[0]&~at[v],(1<<v)-1)))   # L
    for i,row in enumerate(adj):
        for u,v in permutations(row,2):
            moves.append((at[u]&at[i]&~at[v],(1<<v)-(1<<u)-(1<<i)))
    states = 1<<((1<<n)-1)
    m = 0
    while True:
        states |= (states & ~at[0])<<1             # all free C moves
        if states&independent:
            return alpha,m,forced
        previous = states
        for source,delta in moves:
            active = previous & source
            states |= active<<delta if delta>0 else active>>(-delta)
        assert previous!=states
        m += 1


def labeled_audit():
    # Compare the rooted isomorphism classes on at most six vertices to
    # all labeled graphs.  Each edge in G-p lies in at most one cycle iff
    # there are at most two simple paths between its ends including that edge.
    for n in range(1,7):
        def valid(edges):
            adj = [set() for _ in range(n)]
            for a,b in edges:
                adj[a].add(b)
                adj[b].add(a)
            seen = {0}
            todo = [0]
            for i in todo:
                for j in adj[i]-seen:
                    seen.add(j)
                    todo.append(j)
            if len(seen)!=n:
                return False

            def paths(a,b,used):
                if a==b:
                    return 1
                return sum(paths(v,b,used|{v}) for v in adj[a]-used)

            return all(not a or paths(a,b,{0,a})<=2 for a,b in edges)

        labeled = set()
        for edges in boards(n-1):
            assert frozenset(edges) not in labeled
            for tail in permutations(range(1,n)):
                p = (0,)+tail
                labeled.add(frozenset(tuple(sorted((p[a],p[b]))) for a,b in edges))
        possible = tuple(combinations(range(n),2))
        for k in range(n-1,len(possible)+1):
            for edges in combinations(possible,k):
                assert valid(edges)==(frozenset(edges) in labeled)


def square_stem(n,edges):
    if n!=5 or sum(a==0 for a,b in edges)!=1:
        return False
    # All four vertices have degree two after the leaf is removed.
    return all(sum(a>0 and v in (a,b) for a,b in edges)==2 for v in range(1,n))


def check():
    labeled_audit()
    total = [0,0]
    ties = [0,0]
    for n in range(1,11):
        row = []
        for with_leaf in range(2):
            count = best = 0
            for part in boards(n-1-with_leaf):
                edges = (((0,1),)+tuple((u+1,v+1) for u,v in part)
                         if with_leaf else part)
                alpha,m,forced = direct(n,edges)
                if n<=7:
                    assert solve_component(n,edges)[:2]==(alpha,m)
                d = alpha+m-n
                best = max(best,d)
                count += 1
                assert (5*d==n)==square_stem(n,edges)
                if 5*d==n:
                    assert (alpha,m)==(3,3)
                    ties[with_leaf] += 1
                degree = sum(0 in e for e in edges)
                assert 5*d<=n-int(degree>=2 or not forced)
            row.extend((count,best if count else "-"))
            total[with_leaf] += count
        print(n,*row,flush=True)
    assert total==[273573,44206] and ties==[1,1]
    print('totals',*total,'equality',*ties)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    check()
