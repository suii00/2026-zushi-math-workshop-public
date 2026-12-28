"""Check the rotations of Unmixed.md. No external dependencies."""

from functools import cache
from itertools import combinations, product


def points(mask):
    while mask:
        v = mask & -mask
        yield v
        mask -= v


def test(n, edges, data):
    v = (1 << n) - 1
    g = {x: 0 for x in points(v)}
    for a, b in edges:
        x, y = 1 << a, 1 << b
        g[x] |= y
        g[y] |= x

    def parts(u):
        while u:
            w = u & -u
            todo = w
            while todo:
                j = todo & -todo
                new = g[j] & u & ~w
                w |= new
                todo = (todo - j) | new
            yield w
            u -= w

    if next(parts(v)) != v:
        return
    data[0] += 1

    @cache
    def stable(u):
        if not u:
            return 0, (0,)
        x = u & -u
        a, yes = stable((u ^ x) & ~g[x])
        b, no = stable(u ^ x)
        hit = tuple(y | x for y in yes) if a + 1 >= b else ()
        miss = no if b >= a + 1 else ()
        return max(a + 1, b), hit + miss

    @cache
    def nu(u):
        if not u:
            return 0
        x = u & -u
        return max([nu(u ^ x)] + [1 + nu(u ^ x ^ y) for y in points(u & g[x])])

    def match(u):
        if not u:
            yield ()
            return
        x = u & -u
        if nu(u) == nu(u ^ x):
            yield from match(u ^ x)
        for y in points(g[x] & u):
            z = u ^ x ^ y
            if nu(u) == 1 + nu(z):
                for m in match(z):
                    yield m + ((x, y),)

    alpha, goals = stable(v)
    p = max(nu(v ^ i) for i in goals)
    t = n - alpha - nu(v)
    assert t <= p
    data[1] += p == t
    by_goal = []
    overall = []
    for i in goals:
        if nu(v ^ i) != p:
            continue
        data[2] += 1
        candidates = {}
        for m in match(v ^ i):
            h = v ^ sum(x + y for x, y in m)
            groups = list(parts(h))
            missing = sum(not any(r & i & g[x] and r & i & g[y] for r in groups)
                          for x, y in m)
            # Intersect the maximum independent sets directly.
            s = h
            for j in stable(h)[1]:
                s &= j
            mix = []
            for x, y in m:
                if bool(g[x] & s) != bool(g[y] & s):
                    mix.append((y, x) if g[x] & s else (x, y))
            key = frozenset(x | y for x, y in m)
            candidates[key] = (missing, len(groups), -s.bit_count(), mix, s, h, m)
            data[3] += 1
            data[4] += bool(mix)

        best = min(a + b for a, b, *_ in candidates.values())
        lex = min((b, a) for a, b, *_ in candidates.values())
        largest = min(c for _, _, c, *_ in candidates.values())
        selected = [c for a, b, c, *_ in candidates.values() if a + b == best]
        by_goal.append((largest, min(selected)))
        for key, (a, b, c, mix, s, h, m) in candidates.items():
            groups = list(parts(h))
            for x, y in mix:
                moves = 0
                for r in groups:
                    if r & s or not (g[x] & r & i):
                        continue
                    for z in points(g[x] & r & ~i):
                        after = (key - {x | y}) | {x | z}
                        aa, bb, *_ = candidates[after]
                        assert aa <= a and bb <= b and aa + bb < a + b
                        moves += 1
                assert moves
                data[5] += moves
            if (b, a) == lex:
                assert not mix
                overall.append(((b, a), s, h, m, i))
            if a + b != best:
                continue
            assert not mix
            data[6] += 1
            if p != t:
                continue
            data[7] += 1
            owner = {}
            for x, y in m:
                hits = [r for r in groups if r & s & (g[x] | g[y])]
                if not hits:
                    continue
                assert len(hits) == 1
                owner[x] = owner[y] = hits[0]
            for r in groups:
                if r & s:
                    continue
                d = sum(x + y for x, y in m if x not in owner and g[x] & r)
                if d:
                    assert all(g[z] & (r | d) == (r | d) ^ z for z in points(r | d))
                links = [(owner[z], u) for z in owner for u in points(g[z] & (r | d))]
                if len({o for o, _ in links}) >= 2:
                    data[8] += 1
                    if d:
                        assert len({u for _, u in links}) == 1
                    else:
                        assert len({bool(i & u) for _, u in links}) == 1
    optimum = min(value for value, *_ in overall)
    for value, s, h, m, i in overall:
        if value != optimum:
            continue
        data[9] += 1
        groups = list(parts(h))
        balanced = sum(r for r in groups if not r & s)
        for u, w in m:
            if not (g[u] | g[w]) & s:
                continue
            for x, y in ((u, w), (w, u)):
                contacts = g[x] & balanced
                if not contacts:
                    continue
                data[10] += 1
                dest = [r for r in groups if r & s & g[y]]
                assert len(dest) == 1
                assert not (g[y] & h & ~(dest[0] & s) & ~balanced)
                if g[y] & balanced:
                    data[11] += 1
                    assert g[y] & balanced == contacts and contacts.bit_count() == 1
    return n, alpha, nu(v), t, p, sorted(set((-a, -b) for a, b in by_goal))


def main():
    for n in range(2, 7):
        data = [0] * 12
        pairs = list(combinations(range(n), 2))
        for k in range(n - 1, len(pairs) + 1):
            for edges in combinations(pairs, k):
                test(n, edges, data)
        print(n, data)
    for a, b in product(range(2, 5), repeat=2):
        e = [(i, (i + 1) % (2 * a)) for i in range(2 * a)]
        e += [(2 * a, i) for i in range(2 * a)]
        k = 2 * a + 1
        e += [(k + i, k + (i + 1) % (2 * b)) for i in range(2 * b)]
        e.append((2 * a, k))
        print("cycles", a, b, test(k + 2 * b, e, [0] * 12))
    for r in (2, 3, 4, 6):
        for l in (2, 3):
            edges = list(combinations(range(r), 2)) if r <= 4 else [
                (i, (i + 1) % r) for i in range(r)]
            for j in range(l):
                offset = r + 3 * j
                edges += list(combinations(range(offset, offset + 3), 2))
                edges.append((offset, 2 * j if r > 4 else 0))
            data = [0] * 12
            print("joined", r, l, test(r + 3 * l, edges, data), data)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
