"""Two unknown destinations and arbitrary signed permutations."""
from itertools import product
from random import Random

from face_oracle import isometries, survival
from face_cycles import split, power
from face_small import enters, restrictions
from two_faces import random_table


def solve(k, g, a, raw_b):
    ps, neg, base = split(k, g)
    bs, residual, origin = split(k, power(g, 2))
    origin = base | (origin & neg)
    inv = [0] * len(g)
    for x, y in enumerate(g):
        inv[y] = x
    b = [(inv[raw_b[g[x]][0]], raw_b[g[x]][1]) for x in range(1 << k)]
    calls = 0

    def query(tab, x):
        nonlocal calls
        calls += 1
        y, dest = tab[x]
        d = x ^ y
        r = next((block for block in bs if block & d), 0)
        return r, dest

    def search(tab, direction, x):
        done = fixed = 0
        while True:
            r, j = query(tab, x)
            if j == direction:
                if not neg or query(tab, x ^ neg)[1] == j:
                    return True
                return False
            if j is not None:
                return tab, direction, x, fixed, True
            if not r or fixed & r:
                return False
            fixed |= r
            if r & (done | neg):
                return tab, direction, x ^ r, fixed, False
            p = next(p for p in ps if r & p)
            done |= p
            x ^= p

    def decide():
        u = search(a, 0, origin)
        start = origin
        if u is not True and u is not False:
            start = u[2]
            for group in ps:
                value = (start ^ origin) & group
                if value not in (0, group):
                    start ^= next(r for r in bs if value & r)
        v = search(b, 1, start)
        if u is True or v is True:
            return True
        if u is False or v is False:
            return False
        if u[4]:
            u, v = v, u
        left, i, x, fa, _ = u
        right, j, y, fb, hit = v
        if (x ^ y) & fa & fb:
            return False
        z = (y & ~fa) | (x & fa)
        fixed = fa | fb

        def find(tab, target):
            nonlocal z, fixed
            while True:
                r, dest = query(tab, z)
                if dest is not None:
                    return dest == target
                if not r or r & fixed:
                    return False
                fixed |= r
                z ^= r

        if not hit and not find(right, i):
            return False
        if not find(left, j):
            return False
        if query(right, z ^ residual)[1] != i:
            return False
        return not residual or query(left, z ^ residual)[1] == j

    result = decide()
    bound = max(2 * (len(ps) + 1 + bool(neg)),
                len(bs) + 5 + bool(residual))
    assert calls <= bound, (calls, bound, g, a, b)
    return result


def main():
    assert __debug__
    count = 0
    for g in isometries(2):
        for a, b in product(restrictions(), repeat=2):
            def norm(x):
                return (x & 3, (x >> 2).bit_length() - 1 if x >> 2 else None)
            result = solve(2, g, list(map(norm, a)), list(map(norm, b)))
            assert result != enters(g, a, b)
            count += 1
    print("exhaustive", count)

    rng = Random(1276)
    count = 0
    for k in range(1, 9):
        for _ in range(1500):
            p = rng.sample(range(k), k)
            c = rng.randrange(1 << k)
            g = [c ^ sum(((x >> i) & 1) << j for i, j in enumerate(p))
                 for x in range(1 << k)]
            a = random_table(k, rng.choice((0, 1, None)), rng)
            b = random_table(k, rng.choice((0, 1, None)), rng)
            result = solve(k, g, a, b)
            faces = [{x: 1 << j for x, (_, j) in enumerate(tab) if j is not None}
                     for tab in (a, b)]
            assert result == (survival(k, 2, g, faces) is None)
            count += 1
    print("mixed", count)


if __name__ == "__main__":
    main()
