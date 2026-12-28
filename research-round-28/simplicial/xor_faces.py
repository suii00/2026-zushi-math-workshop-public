"""Optimal two-direction test when a known set of coordinates is complemented."""
from collections import Counter
from itertools import product
from random import Random

from face_small import enters, restrictions
from two_faces import random_table


def solve(k, mask, a, b):
    # Both inputs are indexed as in TwoFaces.md.
    calls = 0

    def query(table, x):
        nonlocal calls
        calls += 1
        return table[x]

    def discover(table, x, fixed, pause):
        # A miss that contradicts the other table still forces a bit for
        # this table. If necessary we forget the other table and continue.
        known = 0
        while True:
            y, dest = query(table, x)
            if dest is not None:
                return x, known, dest
            bit = x ^ y
            if not bit or bit & known:
                return x, known, "empty"
            known |= bit
            x = y
            if bit & fixed:
                return x, known, "conflict"
            if pause and bit & mask:
                return x, known, "pause"

    def self_loop(table, direction, x, known, dest):
        if known & mask or dest == "empty":
            return False
        if dest == "conflict":
            x, additional, dest = discover(table, x, known, True)
            if additional & known:
                return False
        return dest == direction and query(table, x ^ mask)[1] == direction

    def common(x, fixed, first, second, target):
        y, more, j = discover(first, x, fixed, False)
        if j != target:
            return False
        z, _, i = discover(second, y, fixed | more, False)
        return i == 1 - target and (y == z or query(first, z)[1] == target)

    def decide():
        x, fa, i = discover(a, 0, 0, True)
        if i in ("empty", 0):
            if self_loop(a, 0, x, fa, i):
                return True
            return self_loop(b, 1, 0, 0, "conflict")
        y, fb, j = discover(b, x, fa, True)
        if j in ("empty", "conflict", 1):
            return self_loop(b, 1, y, fb, j)
        fixed = fa | fb
        if i == "pause" and j == "pause":
            return common(y, fixed, a, b, 1)
        if i == 1 and j == 0:
            return x == y or query(a, y)[1] == 1
        if i == 1:
            z, _, dest = discover(b, y, fixed, False)
            return dest == 0 and query(a, z)[1] == 1
        z, _, dest = discover(a, y, fixed, False)
        return dest == 1 and (z == y or query(b, z)[1] == 0)

    answer = decide()
    assert calls <= max(k + 3, 2 * (k - mask.bit_count() + 2))
    return answer, calls


def main():
    assert __debug__
    rows = restrictions()
    for mask in (1, 2, 3):
        counts = Counter()
        g = [x ^ mask for x in range(4)]
        for a, b in product(rows, repeat=2):
            def norm(x):
                return (x & 3, (x >> 2).bit_length() - 1 if x >> 2 else None)
            left = [norm(x) for x in a]
            right = [norm(b[g[x]] ^ mask) for x in range(4)]
            result, calls = solve(2, mask, left, right)
            assert result != enters(g, a, b)
            counts[calls] += 1
        print("mask", mask, "calls", sorted(counts.items()))

    rng = Random(8003)
    total = 0
    for k in range(1, 10):
        for mask in range(1, 1 << k):
            for i, j in product((0, 1, None), repeat=2):
                a, b = random_table(k, i, rng), random_table(k, j, rng)
                direct = any((a[x][1] == 0 and a[x ^ mask][1] == 0)
                             or (b[x][1] == 1 and b[x ^ mask][1] == 1)
                             or (a[x][1] == 1 and b[x][1] == 0)
                             for x in range(1 << k))
                result, _ = solve(k, mask, a, b)
                assert result == direct
                total += 1
    print("mixed examples", total)


if __name__ == "__main__":
    main()
