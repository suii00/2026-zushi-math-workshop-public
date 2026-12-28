"""Recover only the part of each active face that can lie on a cycle."""
from itertools import product
from math import lcm
from random import Random

from face_oracle import all_maps, isometries, survival


def power(g, exp):
    out = list(range(len(g)))
    while exp:
        if exp & 1:
            out = [g[x] for x in out]
        g = [g[x] for x in g]
        exp //= 2
    return out


def split(k, g):
    # The point "origin" is fixed on all positive cycles. Its negative bits are 0.
    unused = (1 << k) - 1
    positive = []
    negative = origin = 0
    while unused:
        j = root = unused & -unused
        val = block = zero = 0
        while not block & j:
            block |= j
            unused ^= j
            zero |= j * val
            j = g[j] ^ g[0]
            val ^= int(bool(g[0] & j))
        assert j == root
        if val:
            negative |= block
        else:
            positive.append(block)
            origin |= zero
    return positive, negative, origin


def recover(k, blocks, query):
    positive, negative, s = blocks
    budget = 1 + len(positive) + bool(negative)
    fixed = 0
    while True:
        t, v = query(s)
        budget -= 1
        assert budget >= 0
        if v:
            break
        change = t ^ s
        if not change or change & (fixed | negative):
            return {}
        group = next(mask for mask in positive if mask & change)
        s ^= group
        fixed |= group
    if negative:
        budget -= 1
        assert budget >= 0
        if not query(s ^ negative)[1]:
            return {}
    for group in positive:
        if not fixed & group:
            budget -= 1
            assert budget >= 0
            if not query(s ^ group)[1]:
                fixed |= group
    return {x: v for x in range(1 << k) if not fixed & (s ^ x)}


def check(k, m, g, queries):
    h = power(g, lcm(*range(1, m + 1)))
    blocks = split(k, h)
    before, after = [], []
    for q in queries:
        face = {x: q(x)[1] for x in range(1 << k) if q(x)[1]}
        old = set(face)
        while True:
            new = {x for x in old if h[x] in old}
            if new == old:
                break
            old = new
        answer = recover(k, blocks, q)
        assert answer == {x: face[x] for x in old}
        before.append(face)
        after.append(answer)
    assert (survival(k, m, g, before) is None) == (survival(k, m, g, after) is None)


def arbitrary(pattern, target):
    # A normal coordinate tests the first condition that fails.
    def q(x):
        for i, bit in enumerate(pattern):
            if bit >= 0 and (x >> i) & 1 != bit:
                return x ^ (1 << i), 0
        return x, 1 << target
    return q


def main():
    assert __debug__
    count = 0
    for k, m in ((1, 1), (1, 2), (2, 1)):
        for f in all_maps(k, m):
            def make(i):
                return lambda s: (f[s | (1 << (k + i))] % (1 << k),
                                  f[s | (1 << (k + i))] >> k)
            for g in isometries(k):
                check(k, m, g, [make(i) for i in range(m)])
                count += 1
    print("maps", count)
    count = 0
    for k in range(4):
        for g in isometries(k):
            for pattern in product(range(-1, 2), repeat=k):
                for m in (1, 2, 3):
                    check(k, m, g, [arbitrary(pattern, (i + 1) % m) for i in range(m)])
                    count += 1
    print("uniform examples", count)
    rng = Random(28400676864)
    for _ in range(1000):
        k = rng.randrange(1, 8)
        m = rng.randrange(1, 7)
        perm = rng.sample(range(k), k)
        flips = rng.randrange(1 << k)
        g = [flips ^ sum(((s >> i) & 1) << j for i, j in enumerate(perm))
             for s in range(1 << k)]
        queries = [arbitrary([rng.choice([-1, -1, 0, 1]) for _ in range(k)], rng.randrange(m))
                   for _ in range(m)]
        check(k, m, g, queries)
    print("mixed examples", 1000)


if __name__ == "__main__":
    main()
