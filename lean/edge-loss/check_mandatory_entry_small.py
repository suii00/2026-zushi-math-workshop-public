"""Independent graph enumeration and play for MandatoryEntry.md."""

from collections import Counter
from itertools import combinations
import sys

from check_rank_three_small import MISSING, exact, graphs
from check_rank_four_inside_small import Board
from check_two_theta_small import noncactus


def entrances():
    counts, excess = Counter(), Counter()
    for n, edges in graphs(7):
        if len(edges) != n+2 or not noncactus(n, edges):
            continue
        h = Board(n, edges, 0)
        for q, v in combinations(range(n), 2):
            if not any(s.bit_count() == h.alpha and not s & ((1 << q) | (1 << v))
                       for s in h.independent):
                continue
            for size in (1, 3):
                body = edges+[(q, n), (v, n)]+[(n+i, n+i+1) for i in range(size-1)]
                a = Board(n+size, body, n)
                assert a.t == 1 and a.alpha == h.alpha+(size+1)//2
                for tail in range(2):
                    if n+size+tail > 10:
                        continue
                    b = Board(n+size+1, body+[(n, n+size)], n+size) if tail else a
                    d = b.exact()+b.alpha-b.n
                    assert 5*d <= b.n
                    counts[size, tail] += 1
                    excess[d] += 1
    print("P and stem", sorted(counts.items()), "total", counts.total())
    print("by d", sorted(excess.items()))


def four(rows):
    assert len(rows) == 34 and all(len(r) == 34 for r in rows)
    total = Counter()
    for n, edges in graphs(6):
        shifted = [(a+4, b+4) for a, b in edges]
        for b, (t, fields) in enumerate(exact(n, edges)):
            if t:
                continue
            z = Board(n, edges, b)
            for y in range(n):
                local = [(0, 1), (0, 2), (2, 3), (3, b+4), (1, y+4)]
                full = local+shifted
                g = Board(n+4, full, 0)
                if g.t != 1 or g.alpha != z.alpha+2:
                    continue
                tt, values = next(exact(n+4, full))
                assert tt == 1
                for row, score in zip(rows, values, strict=False):
                    for cost, v in zip(row, fields, strict=False):
                        if cost != MISSING and v != MISSING:
                            assert score >= v+cost-10
                total[n] += 1
    print("four local vertices", sorted(total.items()), "total", total.total())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    entrances()
    four([list(map(int, line.split())) for line in sys.stdin])
