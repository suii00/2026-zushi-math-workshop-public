"""Independent small-graph tests for BranchingCactus.md."""
from heapq import heappop, heappush
from itertools import permutations


def costs(n, edges, marks):
    full = (1 << n) - 1
    bad = sum(1 << v for v in marks)
    adj = [set() for _ in range(n)]
    masks = []
    for k, j in edges:
        adj[k].add(j)
        adj[j].add(k)
        masks.append((1 << k) | (1 << j))
    goals = [s for s in range(1 << n) if all(s & m != m for m in masks)]
    allowed = [s for s in goals if not s & bad]
    alpha = max(s.bit_count() for s in goals)
    assert alpha == max(s.bit_count() for s in allowed)
    jumps = [((1 << u) | (1 << v), 1 << w, 1)
             for v in range(n) for u, w in permutations(adj[v], 2)]
    ds, ds0 = [], []
    for k in range(n):
        r = 1 << k
        steps = jumps + [(r, 0, 1), (0, r, 0)]
        for y in adj[k]:
            steps.extend([(r | (1 << y), 0, 1), (r, 1 << y, 1)])
        dist = [10**9] * (1 << n)
        dist[full] = 0
        queue = [(0, full)]
        while queue:
            cost, state = heappop(queue)
            if cost != dist[state]:
                continue
            for pre, empty, fee in steps:
                if pre & state != pre or empty & state:
                    continue
                new = state ^ pre ^ empty
                if cost + fee < dist[new]:
                    dist[new] = cost + fee
                    heappush(queue, (dist[new], new))
        ds.append(min(dist[s] for s in goals) + alpha - n)
        ds0.append(min(dist[s] for s in allowed) + alpha - n)
    return alpha, ds, ds0


def main():
    # Two marks, two leaves on each, a pentagon with two incident triangles.
    edges = [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)]
    edges += [(6+i, 6+(i+1) % 5) for i in range(5)]
    edges += [(0, 6), (0, 7), (1, 8), (1, 9)]
    a, ds, ds0 = costs(11, edges, [0, 1])
    assert a == 6 and max(ds0) <= 2
    print("pentagon", a, ds, ds0)

    # Replace each edge of a triangle by three two-edge paths.
    edges = []
    for i in range(3):
        for mid in range(3+3*i, 6+3*i):
            edges.extend([(i, mid), (mid, (i+1) % 3)])
    a, ds, ds0 = costs(12, edges, [0, 1, 2])
    assert a == 9 and max(ds0) <= 2
    print("three arms", a, ds, ds0)

    # With one leaf on each mark, simply requiring both marks empty may fail.
    edges = [(i, i+1) for i in range(6)] + [(4, 7), (7, 8)]
    a, ds, ds0 = costs(9, edges, [5, 7])
    assert (a, ds[0], ds0[0]) == (5, 1, 2)
    print("path fork", a, ds, ds0)


if __name__ == "__main__":
    main()
