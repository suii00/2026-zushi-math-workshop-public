"""Direct play on small graphs in CactusBridgeChain.md."""

from collections import Counter
from functools import cache
import sys

from check_rank_three_small import exact, graphs


def examples():
    pieces = [(1, [])] + [(n, edges) for n, edges in graphs(4) if len(edges) <= n]

    def extend(n, edges, x, depth):
        for size, other in pieces:
            if n+size > 9:
                continue
            shifted = [(n+a, n+b) for a, b in other]
            for y in range(n, n+size):
                linked = edges+shifted+[(x, y)]
                yield n+size, linked, y, depth+1
                yield from extend(n+size, linked, y, depth+1)

    for n, edges in graphs(6):
        if len(edges) == n+2:
            for x in range(n):
                yield from extend(n, edges, x, 0)

    # Extend K4 by two and three consecutive triangles.
    n, edges, x = 4, [(a, b) for b in range(4) for a in range(b)], 0
    for depth in range(1, 4):
        edges = edges+[(x, n), (n, n+1), (n+1, n+2), (n+2, n)]
        x, n = n, n+3
        if depth >= 2:
            yield n, edges, x, depth


def check(lines):
    size = int(next(lines))
    rows = [tuple(map(int, next(lines).split())) for _ in range(size)]
    assert size == 12172 and all(len(r) == 41 for r in rows)
    assert not any(line.strip() for line in lines)

    @cache
    def mask(column, score):
        return sum(1 << i for i, row in enumerate(rows) if row[column] <= score)

    mandatory = mask(0, 1) ^ mask(0, 0)
    ranks, depths = Counter(), Counter()
    for n, edges, x, depth in examples():
        order = list(range(n))
        order[x], order[0] = 0, x
        relabelled = [(order[a], order[b]) for a, b in edges]
        t, fields = next(exact(n, relabelled))
        possible = mandatory if t else mask(0, 0)
        for j, value in enumerate(fields, 1):
            possible &= mask(j, value)
        assert possible, (n, edges, x, t, fields)
        ranks[len(edges)-n+1] += 1
        depths[depth] += 1
    print("ranks", sorted(ranks.items()), "depths", sorted(depths.items()))
    print("total", ranks.total(), "fields", 40*ranks.total())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check(iter(sys.stdin))
