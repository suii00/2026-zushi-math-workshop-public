"""Fixed-hole repair and head phases, independent of the price algorithms."""
from collections import Counter
from itertools import combinations, permutations

from check_feedback import graph, repair, subsets
from check_small_fans import tables
from check_slope import components, independent


def states(n, edges):
    at, size, pair = tables(n)
    stable = (1 << (1 << n))-1
    for i, j in edges:
        stable &= ~pair[min(i, j), max(i, j)]

    def largest(family):
        return max(i for i, masks in enumerate(size) if masks & family)

    return at, stable, largest


def data(n, vertices, edges, adj, count):
    at, stable, largest = states(n, edges)
    jumps = [(at[i] & at[j] & ~at[k], (1 << k)-(1 << i)-(1 << j))
             for j in range(n) for i, k in permutations(adj[j], 2)]
    values, phases = [], []
    for e in range(n):
        reached = 1 << ((1 << n)-1-(1 << e))
        while True:
            before = reached
            for legal, delta in jumps:
                bits = reached & legal
                reached |= bits << delta if delta > 0 else bits >> -delta
            if before == reached:
                break
        values.append(largest(stable & reached))
        for length in (1, 2):
            u = n+length-1
            tail = [e, *range(n, u+1)]
            board = edges.union(zip(tail, tail[1:]), combinations(range(u+1, u+4), 2),
                                [(u, u+1), (u, u+2)])
            _, family, best = states(u+4, board)
            alpha = largest(stable & ~at[e] if length % 2 else stable)
            assert best(family) == alpha+(length+1)//2+1
            phases.append(alpha)
            count["phases"] += 1
    return values, phases, [s for s in subsets(vertices) if independent(adj, s)]


def check(n, count):
    vertices = frozenset(range(n))
    all_edges = frozenset(combinations(range(n), 2))
    boards = {}
    for edges in subsets(all_edges):
        adj = graph(n, edges)
        if len(list(components(adj, vertices))) == 1:
            boards[edges] = data(n, vertices, edges, adj, count)
            count["connected"] += 1
    for small, (fs, alphas, ends) in boards.items():
        h = graph(n, small)
        for extra in subsets(all_edges-small):
            large = small | extra
            g = graph(n, large)
            fb, alphab, _ = boards[large]
            z = next(s for s in subsets(vertices)
                     if all(i in s or j in s for i, j in extra))
            assert all(y >= x-2*len(z) for x, y in zip(fs, fb))
            assert all(0 <= x-y <= len(z) for x, y in zip(alphas, alphab))
            for terminal in ends:
                moves = repair(h, g, terminal, z)
                count["repairs"] += 1
                count["two moves at one vertex"] += int(moves == 2 and len(z) == 1)
            count["pairs"] += 1
            count["holes"] += n


def arithmetic():
    # The lattice step in the exponent and the structural consequence.
    for k in range(2, 201):
        c = 54 if k % 2 == 0 or k >= 11 else 60
        for s in range(k+1):
            for delta in range(s+1):
                j = k-2*s+delta
                beta = max(0, (k-c-62*s+31*delta+1)//2)
                for b in {0, max(0, beta-1), beta, beta+1}:
                    p = max(5*j, (31*j-2*b+5)//6)
                    assert (j <= 1 or p <= 5*k+c//6) == (62*s+2*b-31*delta >= k-c)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    stats = Counter()
    for order in range(1, 6):
        check(order, stats)
    print(dict(stats))
    arithmetic()
    print("integer comparisons through k=200")
