"""Exhaustive verification of CoverMax.md. Python 3.12, no dependencies."""

from functools import cache
from itertools import combinations, product


def bits(x):
    while x:
        i = x & -x
        yield i
        x ^= i


def components(c, adj):
    while c:
        z = c & -c
        used = z
        while z:
            i = z & -z
            z ^= i
            new = adj[i] & c & ~used
            z |= new
            used |= new
        yield used
        c ^= used


def survey(n, es, data, named=False):
    g = {1 << i: 0 for i in range(n)}
    for i, j in es:
        x, y = 1 << i, 1 << j
        g[x] |= y
        g[y] |= x
    v = (1 << n) - 1
    if next(components(v, g)) != v:
        return
    data[0] += 1

    @cache
    def neighbors(z):
        if not z:
            return 0
        b = z & -z
        return g[b] | neighbors(z ^ b)

    def independent(z):
        return not (neighbors(z) & z)

    def matchings(c):
        if not c:
            yield ()
            return
        x = c & -c
        yield from matchings(c ^ x)
        for y in bits(g[x] & c):
            for m in matchings(c ^ x ^ y):
                yield m + ((x, y),)

    alpha = max(z.bit_count() for z in range(v + 1) if independent(z))
    sets = [z for z in range(v + 1) if z.bit_count() == alpha and independent(z)]
    p = max(len(m) for i in sets for m in matchings(v ^ i))
    r = 2 * (alpha + p) - n
    assert r >= 0
    bistable = len(sets) == 2 and sets[0] ^ sets[1] == v
    assert (r == 0) == (bistable or (n % 2 == 0 and alpha == 1))
    data[1] += r == 0
    candidates = []
    for i in sets:
        for m in matchings(v ^ i):
            if len(m) != p:
                continue
            data[2] += 1
            d = sum(x + y for x, y in m)
            z = v ^ i ^ d
            assert independent(z)
            eq, strict = [], []
            for part in components(v ^ d, g):
                u, w = part & i, part & z
                assert u.bit_count() >= w.bit_count()
                if u.bit_count() == w.bit_count():
                    eq.append(part)
                    assert {j & part for j in sets if not j & d} == {u, w}
                else:
                    strict.append(part)
                    assert {j & part for j in sets if not j & d} == {u}
            s = sum(strict) & i
            for x, y in m:
                if (g[x] | g[y]) & s:
                    continue
                data[3] += 1
                touched = (g[x] | g[y]) & ~d
                assert touched in eq and touched.bit_count() == 2
                assert g[x] & g[y] & touched == touched
            candidates.append((i, m, s, eq, strict))
    best = max(s.bit_count() for _, _, s, _, _ in candidates)
    for i, m, s, eq, strict in candidates:
        if s.bit_count() != best:
            continue
        data[4] += 1
        h = s | sum(eq) | sum(strict)
        for x, y in m:
            for a, b in ((x, y), (y, x)):
                if not g[b] & s:
                    continue
                for part in eq:
                    for u in bits(g[a] & part):
                        data[5] += 1
                        owner = [j for j in strict if j & s & g[b]]
                        assert len(owner) == 1
                        t = owner[0]
                        assert g[b] & h & ~(u | (t & s)) == 0
                        assert (t & s).bit_count() * 2 == t.bit_count() + 1
                        assert (t & s).bit_count() * 2 >= part.bit_count()
                if not g[a] & s:
                    data[6] += 1
                    assert g[b] & h & ~s == 0
                    assert sum(min((g[a] & j & i).bit_count(),
                                   (g[a] & j & ~i).bit_count()) for j in eq) >= 2
    if named:
        print("example", n, alpha, p, r, best, data[4:])


def main():
    for n in range(2, 7):
        pool = list(combinations(range(n), 2))
        data = [0] * 7
        for m in range(n - 1, len(pool) + 1):
            for es in combinations(pool, m):
                survey(n, es, data)
        print(n, data)

    # An even cycle, a vertex adjacent to it, and a second even cycle.
    for k, j in product(range(2, 5), repeat=2):
        es = [(t, (t + 1) % (2 * k)) for t in range(2 * k)]
        es += [(2 * k, t) for t in range(2 * k)]
        a = 2 * k + 1
        es += [(a + t, a + (t + 1) % (2 * j)) for t in range(2 * j)]
        es += [(2 * k, a)]
        survey(2 * (k + j) + 1, es, [0] * 7, True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
