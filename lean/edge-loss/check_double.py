"""Check the change from two losses to one by an exhaustive search.

R has vertices p, q, an independent triple I and a clique S of size 4.
All points outside I see all of I. The vertices p and q are adjacent,
p has no neighbors in S, and q has b neighbors in S.
"""
from functools import cache
from itertools import combinations, product


def board(b, keep_p, keep_q):
    d, t, x, p, q = range(4, 9)
    indep, clique = range(9, 12), range(12, 16)
    edges = [(0, 1), (1, d), (d, 2), (2, 3), (d, t), (t, x), (p, q)]
    edges.extend(combinations(clique, 2))
    edges.extend(product(indep, [p, q, *clique]))
    edges.extend((q, v) for v in clique[:b])
    if keep_p:
        edges.append((x, p))
    if keep_q:
        edges.append((x, q))
    adj = [set() for _ in range(16)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def solve(adj):
    # A jump with support mask m and destination bit d changes s to s^m.
    n = len(adj)
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    label = {e: 1 << i for i, e in enumerate(edges)}
    routes = []
    for v in range(n):
        for u in adj[v]:
            for w in adj[v]:
                if u != w:
                    support = 1 << u | 1 << v | 1 << w
                    a, b = sorted((u, v))
                    c, d = sorted((v, w))
                    routes.append((support, 1 << w, label[a, b] | label[c, d]))

    @cache
    def best(s):
        return max((best(s ^ m) for m, d, _ in routes if s & m == m ^ d),
                   default=s.bit_count())

    initial = [(1 << n)-1-(1 << i) for i in range(n)]
    f = max(map(best, initial))
    all_edges = (1 << len(edges))-1

    @cache
    def common(s):
        # Intersect the used-edge sets over all optimal plays starting at s.
        # For an empty family, take the whole edge set as intersection.
        if best(s) < f:
            return all_edges
        if s.bit_count() == f:
            return 0
        result = all_edges
        for m, d, used in routes:
            if s & m == m ^ d:
                result &= used | common(s ^ m)
        return result

    mask = all_edges
    for s in initial:
        mask &= common(s)
    mandatory = {e for e in edges if mask & label[e]}
    return f, best.cache_info().currsize, mandatory


def main():
    total = 0
    for b in range(3):
        values = []
        for keep_p, keep_q in [(True, True), (True, False), (False, True)]:
            value, count, mandatory = solve(board(b, keep_p, keep_q))
            if keep_p and keep_q:
                # All edges of the five-point fork and its tail are bridges.
                # Every other edge outside mandatory can be deleted without
                # lowering F, as an optimal play avoiding it survives.
                nonbridges = {e for e in mandatory if e[0] >= 6}
                assert nonbridges == ({(6, 7), (6, 8)} if b == 0 else {(6, 8)})
            total += count
            values.append(value)
        print("degree of q in R:", 4+b, "F(G), F(G-xq), F(G-xp):", *values)
        assert values == [7, 6, 6 if b == 0 else 7]
    print("positions:", total)


if __name__ == "__main__":
    main()
