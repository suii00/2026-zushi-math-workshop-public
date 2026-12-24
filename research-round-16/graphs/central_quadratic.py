"""Exact checks for the central-switch deficit bound."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import isqrt


def power(exponent):
    return Fraction(2) ** exponent


def penalty(k, depth):
    return 1 + (k - 1 - depth) * power(k - depth)


@lru_cache(None)
def trees(height):
    """Histogram of leaf counts by depth in a full tree of height at most h."""
    rows = {(1,) + (0,) * height}
    if height:
        for a, b in combinations_with_replacement(trees(height - 1), 2):
            rows.add((0,) + tuple(x + y for x, y in zip(a, b)))
    return tuple(sorted(rows))


def forest_gaps(height):
    # Two endpoints before or after a switch. Index by gap from maximum depth.
    rows = {tuple(x + y for x, y in zip(a[::-1], b[::-1]))
            for a, b in combinations_with_replacement(trees(height), 2)}
    for counts in rows:
        assert sum(n << i for i, n in enumerate(counts)) == 2 << height
    return rows


def main():
    full_trees = trees(5)
    for counts in full_trees:
        leaves = sum(counts)
        k = leaves.bit_length() - 1
        deficit = sum(n * penalty(k, depth) for depth, n in enumerate(counts))
        balanced = all(depth in (k, k + 1) or not n for depth, n in enumerate(counts))
        assert deficit == 0 if balanced else deficit >= Fraction(1, 2)
        if any(counts[:k]):
            assert deficit >= 1
    print(f"Full tree deficit checked on {len(full_trees)} histograms of height ≤5.")
    checks = 0
    for left_height, right_height in ((1, 2), (2, 2), (2, 3), (3, 3), (3, 4)):
        k = left_height + right_height
        for left in forest_gaps(left_height):
            for right in forest_gaps(right_height):
                billed = Fraction(0)
                for u, count_u in enumerate(left[1:], 1):
                    for v, count_v in enumerate(right[1:], 1):
                        h = u + v - 1
                        share = penalty(k, k - h) / h
                        assert share >= power(u + v - 2)
                        billed += count_u * count_v * share
                weight = ((2 << left_height) - left[0]) * ((2 << right_height) - right[0])
                assert 4 * billed >= weight
                checks += 1
    print(f"Local Kraft weights and shared charges checked on {checks} pairs of forests.")
    parameters = 0
    for k in range(4, 25):
        n0 = 1 << k
        t = (k + 2) // 2
        p, q = 1 << t, 1 << (k + 2 - t)
        for r in range(2, isqrt(n0 // 4) + 1):
            n = n0 + r
            gain = Fraction((p - 2 * r) * (q - 2 * r), 4)
            assert p > 2 * r and q > 2 * r
            assert gain >= Fraction(2 * r * r, 2 * r - 1)
            lower_gap = Fraction(n, 8 * n0)
            upper = Fraction(n * k, 2) + Fraction(n * r, 2 * n0)
            if r % 2 == 0 or k % 2 == 1:
                assert upper % 1 == Fraction(r * r, 2 * n0) < lower_gap
            if (k, r) in ((4, 2), (6, 4), (8, 8)):
                print(f"n={n}: U={upper}, gap≥{lower_gap}, integer upper={int(upper)-1}")
            parameters += 1
    print(f"Arithmetic checked on {parameters} parameters up to k=24.")


if __name__ == "__main__":
    main()
