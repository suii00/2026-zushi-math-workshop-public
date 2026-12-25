"""Shortest paths bounding a head price, with exact arithmetic in Z[phi]."""

from collections import deque
from itertools import permutations


# Pairs are a+b*phi.
ZERO = (0, 0)
ONE = (1, 0)
PHI = (0, 1)
COST = {"": ZERO, "F": PHI, "S": ONE, "E": (2,-1), "R": (-1,0)}


def add(x, y):
    return (x[0]+y[0], x[1]+y[1])


def sub(x, y):
    return (x[0]-y[0], x[1]-y[1])


def less(x, y):
    a, b = sub(y, x)
    s = 2*a+b
    if b >= 0:
        return s > 0 or 5*b*b > s*s
    return s > 0 and 5*b*b < s*s


def smaller(x, y):
    if x is None or (y is not None and less(y, x)):
        return y
    return x


def divide(x, h):
    if x is None:
        return None
    a, b = x
    for _ in range(h):
        a, b = b-a, a
    return (a, b)


def saving(d):
    return sub((1,1), divide(PHI,d))


def extend(graph, h):
    # Head root is vertex 0. Bit n-1 is the new outermost point.
    assert h >= 1
    size, edges = graph
    edges = list(edges) + [(0, size)] + [(i-1,i) for i in range(size+1,size+h)]
    n = size+h
    adj = [[] for _ in range(n)]
    for i, j in edges:
        adj[i].append(j)
        adj[j].append(i)
    moves = []
    for i, neighbors in enumerate(adj):
        for a,b in permutations(neighbors,2):
            src = (1 << a) | (1 << i)
            moves.append((src | (1 << b), src, ""))
    x = 1 << (n-1)
    y = (x >> 1) if h > 1 else 1
    moves.extend([(x,0,"F"), (x,x,"E"), (x+y,x,"S"), (x+y,x+y,"R")])
    masks = [(1 << i) | (1 << j) for i,j in edges]
    return n, moves, masks


def shortest(n, moves, upper):
    # Lower states use P (packed start or a request issued), H (one hole,
    # no request yet). Upper states remember the first letter up to FS,SF,FF,
    # and separately test the one-letter cycles F and R.
    full = (1 << n)-1
    dist = {(full, "P"): ZERO}
    for i in range(n):
        dist[full ^ (1 << i), "H"] = ZERO
    queue = deque(dist)
    pending = set(queue)
    while queue:
        state = queue.popleft()
        pending.remove(state)
        bits, mode = state
        for mask, src, letter in moves:
            if bits & mask != src:
                continue
            target = mode
            if letter:
                if upper:
                    if mode == "P" and letter == "R":
                        target = "R"
                    elif mode == "H" and letter in "FS":
                        target = letter
                    elif mode+letter in ("FS","SF","FF") or (
                            mode == "A" and letter in "FS"):
                        target = "A"
                    else:
                        continue
                elif mode == "H" and letter in "ER":
                    continue
                else:
                    target = "P"
            nxt = (bits ^ mask, target)
            val = add(dist[state], COST[letter])
            if nxt in dist and not less(val,dist[nxt]):
                continue
            dist[nxt] = val
            if nxt not in pending:
                queue.append(nxt)
                pending.add(nxt)
    return dist


def tables(graph,h):
    n, moves, edges = extend(graph,h)
    tables = []
    for upper in (False,True):
        vals = {}
        for (s,mode), val in shortest(n,moves,upper).items():
            if mode not in (("A","F","R") if upper else ("P",)):
                continue
            if any(s & m == m for m in edges):
                continue
            key = (s.bit_count(), s >> (n-1),mode)
            vals[key] = smaller(vals.get(key),val)
        tables.append(vals)
    return tables


def bounds(data,h,sigma,a):
    low, high = data
    q = (sigma-h)%2
    # Every independent target is reachable from the packed state.
    g = max(j+(q+1-p)//2 for j,p,_ in low)
    lo = hi = None
    for (j,p,_), val in low.items():
        d = 1+q-2*(g-a-j)
        if d >= p:
            lo = smaller(lo,sub(val,saving(d)))
    for (j,p,mode), val in high.items():
        d = 1+q-2*(g-a-j)
        if d < p:
            continue
        if mode == "A":
            hi = smaller(hi,sub(val,saving(p)))
        if (mode,p) in (("R",0),("F",1)):
            hi = ZERO
    if less(lo,ZERO):
        lo = ZERO
    assert hi is None or not less(hi,lo)
    return divide(lo,h), divide(hi,h)


def price(graph,sigma,a):
    h = 1
    while True:
        lo,hi = bounds(tables(graph,h),h,sigma,a)
        if lo == hi:
            return lo,h
        h += 1


def tree(parent):
    return len(parent)+1, tuple((i,j) for i,j in enumerate(parent,1))


def verify_cycle():
    # After R^r, if (r,p) differs from (1,0), reach J>phi^2 in <=5 lifts.
    for r in range(1,7):
        for p in range(2):
            if (r,p) == (1,0):
                continue
            w = "R"*r
            for _ in range(5):
                flags = [1]+[int(a=="R") for a in w]+[p]
                v = ""
                for x,y,t in zip(flags,flags[1:],w+"_"):
                    if x == y:
                        v += "FE"[x]
                    if t in "FE":
                        v += "S" if t == "F" else "R"
                w,p = v,1-p
                val = ZERO
                for t in w:
                    val = add(val,COST[t])
                if less((1,1),val):
                    break
            else:
                raise AssertionError((r,p,w))


if __name__ == "__main__":
    verify_cycle()
    print("R cycles checked")
    graphs = [
        tree((0,1,0,3)),
        tree((0,1,0,3,0,5)),
        tree((0,0,2,3,2,5,2,7)),
        tree((0,1,0,3,0,5,0,7)),
        tree((0,1,0,3,4,5,4,7)),
        tree((0,1,2,0,4,5,4,7)),
    ]
    for G in graphs:
        print(G[0], [price(G,s,0) for s in range(2)])
    for r in range(2,7):
        G = tree(tuple(a for i in range(r) for a in (0,2*i+1)))
        assert price(G,0,0)[0] == (1-r,r-1)
        assert price(G,1,0)[0] == ZERO
        assert all(price(G,s,1)[0] == ZERO for s in (0,1))
    print("subdivided stars 2..6 OK")
