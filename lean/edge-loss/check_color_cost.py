"""An integer, local certificate for the obstruction to a single terminal color."""
from heapq import heappush, heappop
from itertools import permutations


def gadget():
    # Short path 0-1-2, two four-edge branches below the center 2.
    adj = [[] for _ in range(11)]
    for path in ((0, 1, 2), (2, 3, 4, 5, 6), (2, 7, 8, 9, 10)):
        for a, b in zip(path, path[1:]):
            adj[a].append(b)
            adj[b].append(a)
    target = sum(1 << i for i in (1, 3, 5, 7, 9))
    # Use the reduced cost raw + 2*(initial pegs - final pegs).
    moves = [(0, 1, 6, 'C'), (1, 0, 1, 'D'), (3, 0, -4, 'U'), (1, 2, 4, 'L')]
    for m in range(11):
        for a, b in permutations(adj[m], 2):
            moves.append(((1 << m) | (1 << a), 1 << b, 0, 'J'))
    count = [bin(s).count('1') for s in range(1 << 11)]
    arcs = [[] for _ in count]
    for s in range(1 << 11):
        for u, v, charge, c in moves:
            if s & u == u and not s & v:
                t = s ^ u ^ v
                length = charge + 2*(count[s]-count[t])
                assert length >= 0
                arcs[s].append((t, length, c))
    full = (1 << 11)-1
    d = [10**9] * len(arcs)
    d[full] = 0
    heap = [(0, full)]
    while heap:
        value, s = heappop(heap)
        if value != d[s]:
            continue
        for t, length, _ in arcs[s]:
            if d[t] > value + length:
                d[t] = value + length
                heappush(heap, (d[t], t))

    # Direct verification is independent of how the labels d were found.
    assert d[full] == 0 and max(d) < 10**9
    for s, row in enumerate(arcs):
        for t, length, _ in row:
            assert d[t] <= d[s] + length
    goals = [s for s in range(full+1) if not s & ~target]
    minimum = min(d[s] - 2*(11 - count[s]) for s in goals)
    assert minimum == 15
    print('states', len(arcs), 'arcs', sum(map(len, arcs)),
          'goals', len(goals), 'minimum', minimum)


def small():
    from check_clique_cover_small import solve
    for d, expected in [(3, (13, 7)), (5, (20, 8)), (7, (35, 9))]:
        edges = [(i, i+1) for i in range(d)]
        target = sum(1 << i for i in range(0, d, 2))
        for a in (d+1, d+5):
            edges.append((d, a))
            edges.extend((i, i+1) for i in range(a, a+3))
            target |= (1 << a) | (1 << (a+2))
        costs = solve(d+9, edges, 0, target)
        assert costs == expected
        print(d, *costs)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    gadget()
    small()
