"""Solve the uncut boards for Leaves.md, including the two-parent bit test."""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
from check_move_to_leaf import numbers
from check_rank_four_all_small import examples


def maximal(n, edges):
    sets = [s for s in range(1 << n) if all(not (s >> i & s >> j & 1) for i, j in edges)]
    return lambda avoid: max(s.bit_count() for s in sets if not s & avoid)


def run():
    cases, games = Counter(), Counter()
    for n, edges in examples(6):
        f = maximal(n, edges)
        b, c, y, p, x = range(n, n+5)
        for a, l in combinations_with_replacement(range(n), 2):
            graph = edges+[(a, b), (l, c)]
            g = maximal(n+2, graph)
            both = max(g(1 << b), g(1 << c)) < g(0)
            assert both == (f(1 << a) == f(1 << l) == f(1 << a | 1 << l))
            if not both:
                continue
            t = f(0)-f(1 << a)
            assert g(0) == f(0)+2-t
            cases["same" if a == l else "different", t] += 1
            for k in range(3):
                full = graph+[(y, b), (y, c), (p, y), (x, p)]+[(p, x+i+1) for i in range(k)]
                order = n+5+k
                alpha, m, d = numbers(order, full, x)
                assert alpha == g(0)+1+k and d == m+alpha-order and 5*d <= order
                games[order] += 1
    print("parents", sorted(cases.items()))
    print("games", sorted(games.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    run()
