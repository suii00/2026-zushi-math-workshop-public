"""Check the two depth thresholds in MinDepth.md with Python 3.12.

The tree is the path with root 4. Vertices 5,...,n-1 form B.
Enumerate all maximum independent sets and all spanning trees of each
augmented graph, requiring every vertex without children to be selected.
"""
from itertools import combinations


def verify(n, chords, chosen, y):
    spine = [(i, i + 1) for i in range(n - 1)]
    graph = spine + chords
    # The spanning path bounds alpha by ceil(n/2). Independent k-sets
    # on it have increasing indices i_j with i_{j+1} >= i_j + 2, so
    # subtracting j identifies them with ordinary subsets.
    k = (n + 1) // 2
    candidates = []
    for t in combinations(range(n - k + 1), k):
        points = {a + j for j, a in enumerate(t)}
        if all(not (u in points and v in points) for u, v in chords):
            candidates.append(points)
    assert chosen in candidates
    assert {0, n - 1} <= chosen
    assert y not in chosen and (0, y) in chords
    x = y - 1
    if x in chosen:
        assert y - 5 == 4
    else:
        assert y - 5 == 5
        adjacent = {v for u, v in graph if u == x} | {u for u, v in graph if v == x}
        assert adjacent & chosen & set(range(5, n)) == {x - 1}

    weight = sum(abs(i - 4) for i in range(n))
    accepted = 0
    for removed in combinations(graph, len(chords)):
        adjacent = [[] for _ in range(n)]
        for u, v in graph:
            if (u, v) not in removed:
                adjacent[u].append(v)
                adjacent[v].append(u)
        leaves = {i for i in range(n) if i != 4 and len(adjacent[i]) == 1}
        if not any(leaves <= points for points in candidates):
            continue
        dist = {4: 0}
        queue = [4]
        for u in queue:
            for v in adjacent[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    queue.append(v)
        if len(dist) == n:
            accepted += 1
            assert sum(dist.values()) >= weight
    assert accepted > 0
    print(n, k, len(candidates), accepted, weight)


if __name__ == "__main__":
    verify(21, [(0, 9)], set(range(0, 21, 2)), 9)
    verify(20, [(0, 9), (0, 10), (3, 5)], {0, 2, 4, 6, 8, 11, 13, 15, 17, 19}, 10)
