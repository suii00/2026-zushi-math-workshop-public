"""Optimal two-direction test for odd positive cycles."""
from itertools import product
from random import Random

from face_oracle import isometries, survival
from face_cycles import split, power
from face_small import enters, restrictions
from two_faces import random_table


def solve(k, g, left, right):
    positive, mask, _ = split(k, g)
    blocks, residual, origin = split(k, power(g, 2))
    assert mask and all(r.bit_count() % 2 for r in positive)
    inv = power(g, 0)
    for x, y in enumerate(g):
        inv[y] = x
    a = left
    b = [(inv[right[g[x]][0]], right[g[x]][1]) for x in range(1 << k)]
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
            if not bit or bit & (known | residual):
                return x, known, "empty"
            bit = next(r for r in blocks if r & bit)
            known |= bit
            x ^= bit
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

    def finish(first, second, target, z):
        if query(first, z ^ residual)[1] != target:
            return False
        return not residual or query(second, z ^ residual)[1] == 1 - target

    def common(x, fixed, first, second, target):
        y, more, j = discover(first, x, fixed, False)
        if j != target:
            return False
        z, _, i = discover(second, y, fixed | more, False)
        return i == 1 - target and finish(first, second, target, z)

    def decide():
        x, fa, i = discover(a, origin, 0, True)
        if i in ("empty", 0):
            if self_loop(a, 0, x, fa, i):
                return True
            return self_loop(b, 1, origin, 0, "conflict")
        y, fb, j = discover(b, x, fa, True)
        if j in ("empty", "conflict", 1):
            return self_loop(b, 1, y, fb, j)
        fixed = fa | fb
        if i == "pause" and j == "pause":
            return common(y, fixed, a, b, 1)
        if i == 1 and j == 0:
            return finish(a, b, 1, y)
        if i == 1:
            z, _, dest = discover(b, y, fixed, False)
            return dest == 0 and finish(a, b, 1, z)
        z, _, dest = discover(a, y, fixed, False)
        return dest == 1 and finish(b, a, 0, z)

    answer = decide()
    assert calls <= max(len(blocks) + 3 + bool(residual), 2 * len(positive) + 4)
    return answer, calls


def suitable(k, g):
    positive, negative, _ = split(k, g)
    return negative and all(r.bit_count() % 2 for r in positive)


def main():
    assert __debug__
    count = 0
    for g in isometries(2):
        if not suitable(2, g):
            continue
        for a, b in product(restrictions(), repeat=2):
            def norm(x):
                return (x & 3, (x >> 2).bit_length() - 1 if x >> 2 else None)
            result, _ = solve(2, g, list(map(norm, a)), list(map(norm, b)))
            assert result != enters(g, a, b)
            count += 1
    print("exhaustive", count)

    rng = Random(4081)
    count = 0
    for k in range(1, 9):
        for _ in range(2000):
            p = rng.sample(range(k), k)
            c = rng.randrange(1 << k)
            g = [c ^ sum(((x >> i) & 1) << j for i, j in enumerate(p))
                 for x in range(1 << k)]
            if not suitable(k, g):
                continue
            a = random_table(k, rng.choice((0, 1, None)), rng)
            b = random_table(k, rng.choice((0, 1, None)), rng)
            result, _ = solve(k, g, a, b)
            faces = [{x: 1 << j for x, (_, j) in enumerate(tab) if j is not None}
                     for tab in (a, b)]
            assert result == (survival(k, 2, g, faces) is None)
            count += 1
    print("mixed", count)


if __name__ == "__main__":
    main()
