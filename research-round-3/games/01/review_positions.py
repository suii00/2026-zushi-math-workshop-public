"""Cross-check the five rays by enumerating losing positions on actual game boards."""
from collections import defaultdict
from itertools import product


def losing_positions(limits):
    edges = [(i, (i + 1) % 6) for i in range(6)]
    outside = [tuple(k for k in range(6) if k not in edge) for edge in edges]
    losing_pairs = [defaultdict(list) for _ in edges]
    cold = set()
    for board in product(*(range(limit + 1) for limit in limits)):
        contexts = [tuple(board[k] for k in coordinates) for coordinates in outside]
        # Lexicographic order is topological: every proper reduction is earlier.
        reachable = any(
            a <= board[i] and b <= board[j]
            for (i, j), context, table in zip(edges, contexts, losing_pairs)
            for a, b in table.get(context, ())
        )
        if not reachable:
            cold.add(board)
            for (i, j), context, table in zip(edges, contexts, losing_pairs):
                table[context].append((board[i], board[j]))
    return cold


def representative(u, v):
    small = min(u, v)
    base = small if small < 7 else 7 + (small - 7) % 8
    return base + min(6, u - small), base + min(6, v - small)


def main():
    maximum = 64
    limits = [1, 4, 1, maximum, 3, maximum]
    cold = losing_positions(limits)
    for a, b, c, u, e, v in product(*(range(limit + 1) for limit in limits)):
        x, y = representative(u, v)
        assert ((a, b, c, u, e, v) in cold) == ((a, b, c, x, e, y) in cold)

    rays = [
        ((1, 3, 1, 6, 1, 7), lambda t: t == 0),
        ((1, 3, 1, 6, 2, 6), lambda t: t == 0 or t % 8 == 2),
        ((1, 4, 1, 5, 1, 7), lambda t: t % 4 in (0, 1)),
        ((1, 4, 1, 5, 2, 6), lambda t: t % 4 == 0),
        ((1, 4, 1, 5, 3, 5), lambda t: t % 4 == 0),
    ]
    counts = []
    for (a, b, c, u, e, v), criterion in rays:
        parameters = range(maximum - max(u, v) + 1)
        for t in parameters:
            assert ((a, b, c, u + t, e, v + t) in cold) == criterion(t)
        counts.append(sum(criterion(t) for t in parameters))
    print('positions', 80 * (maximum + 1) ** 2, 'P', len(cold))
    print('ray counts', counts)


if __name__ == '__main__':
    main()
