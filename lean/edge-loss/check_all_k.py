"""Two independent small checks for AllK.md. No assumptions on solitaire moves."""

from collections import deque
from itertools import combinations, permutations, product
from math import factorial


def permutations_check(n):
    edges = list(combinations(range(n), 2))
    index = {e: 1 << i for i, e in enumerate(edges)}
    support = []
    perm = []
    perm_vertex = list(permutations(range(n)))
    for p in perm_vertex:
        a = sum(x != p[x] for x in range(n))
        action = [index[tuple(sorted((p[x],p[y])))] for x, y in edges]
        moved = sum(b != 1 << j for j, b in enumerate(action))
        assert 2*moved >= a * (2*n-a-2)
        support.append(a)
        perm.append(action)
    total = large = flagged = 0
    for graph in range(1 << len(edges)):
        sub = [i for i in range(len(edges)) if (graph >> i) & 1]
        autos = [j for j, action in enumerate(perm)
                 if all(action[i] & graph for i in sub)]
        count = len(autos)
        total += count
        moved = sum(any(perm_vertex[j][v] != v for j in autos) for v in range(n))
        assert 2*sum(support[j] for j in autos) >= count*moved
        hits = sum(support[j] >= 1 for j in autos)
        if moved >= 4:
            assert 3*hits >= count
            large += count
        flagged += hits
    classes, rem = divmod(total, factorial(n))
    assert not rem and large <= 3*flagged
    print("graph orbits", n, classes, "nonidentity fixed pairs", flagged)


def distance(adj, src, skip=None):
    d = {src: 0}
    q = deque([src])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in d and (skip is None or {x,y} != skip):
                q.append(y)
                d[y] = d[x]+1
    return d


def shortcut_check():
    # Contract Q to 0. Distances of 1..d are fixed by the path.
    # Vary the levels and all compatible edges of up to two extra points.
    graphs = tested = bypass = 0
    for length, r in [(5,0), (7,1), (8,2)]:
        path = [(i, i+1) for i in range(length)]
        n = length+1+r
        for levels in product(range(1,length+1), repeat=r):
            layer = list(range(length+1)) + list(levels)
            extra = [(i,j) for i,j in combinations(range(n),2)
                     if j > length and abs(layer[i]-layer[j]) <= 1]
            for mask in range(1 << len(extra)):
                edges = path + [v for i,v in enumerate(extra) if mask >> i & 1]
                adj = [set() for _ in range(n)]
                for x, y in edges:
                    adj[x].add(y)
                    adj[y].add(x)
                d = distance(adj,0)
                if any(d.get(v) != layer[v] for v in range(n)):
                    continue
                graphs += 1
                for c in range(r+2,length):
                    if layer.count(c) > 1:
                        continue
                    adj[0].add(c)
                    adj[c].add(0)
                    for x, y in edges:
                        ds = distance(adj,0,{x,y})
                        if len(ds) != n:
                            continue
                        tested += 1
                        if c <= x and y <= length:
                            # On the far side of the shortcut: bypass
                            # the missing edge without using the shortcut.
                            adj[0].remove(c)
                            adj[c].remove(0)
                            assert distance(adj,x,{x,y})[y] <= 3*r+1
                            adj[0].add(c)
                            adj[c].add(0)
                            bypass += 1
                        for v in range(length+1):
                            bound = (1+v-c+3*r if v >= c else max(v,1+c-v))
                            assert ds[v] <= bound
                        assert max(ds.values()) <= max(c,length-c)+4*r+1
                    adj[0].remove(c)
                    adj[c].remove(0)
    print("layered graphs", graphs, "deletions", tested, "bypasses", bypass)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    for order in range(2,6):
        permutations_check(order)
    shortcut_check()
