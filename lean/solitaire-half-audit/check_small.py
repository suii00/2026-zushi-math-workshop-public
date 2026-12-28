"""Cross-check the half bound by playing on every labelled simple graph up to order 6."""

from itertools import combinations


def scores(n, edges):
    # Bits denote pegs, not holes. Ordered endpoints allow both directions.
    board = (1 << n) - 1
    adjacent = [0] * n
    for u, v in edges:
        adjacent[u] |= 1 << v
        adjacent[v] |= 1 << u
    region = 1
    for _ in range(n - 1):
        for v in range(n):
            if region & (1 << v):
                region |= adjacent[v]
    connected = region == board

    jumps = []
    for q, star in enumerate(adjacent):
        for p in range(n):
            if star & (1 << p):
                for r in range(n):
                    if p != r and star & (1 << r):
                        jumps.append(((1 << p) | (1 << q), 1 << r))

    best = [0] * (1 << n)
    alpha = 0
    # Every move reduces the peg count. Numeric mask order alone does not work.
    for a in sorted(range(1 << n), key=int.bit_count):
        independent = all(not (a & (1 << v) and a & adjacent[v]) for v in range(n))
        if independent:
            alpha = max(alpha, a.bit_count())
        # A full component without a hole may have adjacent pegs when play ends.
        ends = [best[(a ^ take) | add] for take, add in jumps
                if a & take == take and not a & add]
        best[a] = max(ends) if ends else a.bit_count()
        if connected and a != board:
            assert independent == (not ends)
    one = [best[board ^ (1 << x)] for x in range(n)]
    paired = all(one[x] + best[board ^ (1 << x) ^ (1 << y)] >= alpha
                 for x in range(n) for y in range(n) if x != y)
    return connected, alpha, one, paired


def check():
    assert scores(1, [])[:3] == (True, 1, [0])
    assert scores(2, []) == (False, 2, [1, 1], False)
    assert scores(3, [(0, 1), (1, 2), (2, 0)])[2] == [1, 1, 1]
    assert scores(4, [(0, 1), (1, 2), (2, 3), (3, 0)]) == (True, 2, [1]*4, True)
    _, alpha, one, _ = scores(5, [(0, 1), (0, 2), (0, 3), (3, 4)])
    assert (alpha, one[3], one[4]) == (3, 1, 3)
    print("n graphs connected ordered_pairs equality_connected")
    for n in range(2, 7):
        pairs = list(combinations(range(n), 2))
        graphs = 1 << len(pairs)
        connected = equality = 0
        for mask in range(graphs):
            edges = [e for k, e in enumerate(pairs) if mask & (1 << k)]
            conn, alpha, one, paired = scores(n, edges)
            assert 2 * max(one) >= alpha, (n, edges, alpha, one)
            if conn:
                connected += 1
                assert paired, (n, edges)
                equality += 2 * max(one) == alpha
        print(n, graphs, connected, n * (n - 1) * connected, equality)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check()
