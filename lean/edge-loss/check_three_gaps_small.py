"""Ordinary one-hole play, without the two-play induction."""

from collections import Counter
from itertools import combinations, product

from check_two_gaps_small import verify
from check_small_fans import tables


def main():
    for a, b in product((0, 1), repeat=2):
        n = 10+a+b
        # K4 -- p -- q -- K4 with optional leaves at p=4 and q=5.
        left, right = range(4), range(6, 10)
        base = set(combinations(left, 2)) | set(combinations(right, 2))
        base.update({(3, 4), (4, 5), (5, 6)})
        if a:
            base.add((4, 10))
        if b:
            base.add((5, 10+a))
        extra = [(i, 4) for i in range(3)]+[(5, i) for i in range(7, 10)]
        count = Counter()
        at, size, pair = tables(n)
        endpoints = at[2] | at[3] | at[6] | at[7]
        for mask in range(64):
            edges = base | {e for i, e in enumerate(extra) if mask >> i & 1}
            independent = (1 << (1 << n)) - 1
            for e in edges:
                independent &= ~pair[e]
            # H consists of the two residual edges and a middle path,
            # with possible chords between the path and those two edges.
            alpha = max(i for i, m in enumerate(size) if independent & m)
            if alpha != 3+int(a+b > 0) or not independent & size[alpha] & ~endpoints:
                continue
            # Two residual edges and a maximum path matching give
            # |H| - alpha edges, so H is Koenig-Egervary.
            assert 2 + (2+a+b)//2 == n-4-alpha
            verify(n, edges, count)
        assert count["graphs"] == count["gap two"] > 0
        print(a, b, count["graphs"], count["separated only"], count["tight"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()
