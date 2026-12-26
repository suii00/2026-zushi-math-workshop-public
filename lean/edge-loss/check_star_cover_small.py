"""Verify the prescribed-target inequality independently on small rooted trees."""

from itertools import combinations

from check_fixed_dfs import distances, independent
from check_unicyclic_small import attach_tree, rooted_trees


def assign(centers, available, adj):
    if not centers:
        return True
    x, *others = centers
    return any(assign(others, available - {i, j}, adj)
               for i, j in combinations(adj[x] & available, 2))


def audit(n):
    full = (1 << n) - 1
    passed = centers = 0
    minimum = None
    for shape in rooted_trees(n):
        edges = []
        assert attach_tree(shape, 0, 1, edges) == n
        adj = [set() for _ in range(n)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        targets = independent(n, edges)
        for mask in targets:
            b = (full ^ mask).bit_count()
            if 3*b > n:
                continue
            inside = {i for i in range(n) if mask >> i & 1}
            outside = sorted(set(range(n)) - inside)
            if not assign(outside, inside, adj):
                continue
            assert all(other == mask or other.bit_count() < len(inside) for other in targets)
            dist = distances(n, edges)
            m = min(d for end, d in enumerate(dist) if end & ~mask == 0)
            slack = 20*b - 1 - 6*(0 in outside) - 13*m
            assert slack >= 0
            minimum = slack if minimum is None else min(minimum, slack)
            centers += 0 in outside
            passed += 1
    print(n, passed, centers, minimum)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for n in range(3, 12):
        audit(n)
