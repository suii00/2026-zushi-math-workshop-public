"""Full games, using no prices, on subdivided entries into a rank-five graph."""

from collections import Counter
from itertools import combinations

from check_move_to_leaf import numbers
from check_rank_four_all_small import examples
from check_rank_three_small import canonical


def graphs():
    seen = set()
    for n, edges in examples(6):
        for edge in combinations(range(n), 2):
            if edge in edges or edge[::-1] in edges:
                continue
            g = edges+[edge]
            key = n, canonical(n, g)
            if key not in seen:
                seen.add(key)
                yield n, g


def test(n, edges):
    assert len(edges) == n+4
    independent = [s for s in range(1 << n)
                   if all(not (s >> i & s >> j & 1) for i, j in edges)]
    alpha = max(s.bit_count() for s in independent)
    opt = [s for s in independent if s.bit_count() == alpha]
    counts = Counter()
    for y in range(n):
        near = [j if i == y else i for i, j in edges if y in (i, j)]
        if len(near) < 2:
            continue
        avoid = any(not ((s >> y | s >> z) & 1) for s in opt for z in near)
        for extra in ([], [(0, 1)], [(0, 1), (0, 2)], [(0, 1), (1, 2)]):
            x = n+1+len(extra)
            g = edges+[(n, y), (n, x)]+[(n+i, n+j) for i, j in extra]
            a, m, d = numbers(x+1, g, x)
            assert a+m == d+x+1 and 5*d <= x+1
            counts["avoidable" if avoid else "other"] += 1
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    summary = Counter()
    for size, board in graphs():
        summary.update(test(size, board))
    print("through six", sorted(summary.items()))
    complete = list(combinations(range(4), 2))
    split = complete+[(i+4, j+4) for i, j in complete[1:]]+[(0, 4)]
    print("bridge", sorted(test(8, split).items()))
