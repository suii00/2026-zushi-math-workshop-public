"""Finite cross-checks for Circuit.md. Each vertex stores (out-take, in-give)."""
from fractions import Fraction
from itertools import accumulate, product
from math import gcd, lcm, prod


class Ring:
    def __init__(self, rates, caps):
        self.n = n = len(rates)
        assert len(caps) == n >= 2
        self.ids = range(n)
        self.a, self.b = zip(*rates)
        self.caps = tuple(caps)
        assert all(a > 0 and b > 0 for a, b in rates)
        # q[i] = q[i-1] * a[i]/b[i].
        rel = tuple(accumulate((Fraction(a, b) for a, b in rates),
                               lambda x, y: x * y))
        assert rel[-1] == 1
        scale = lcm(*(x.denominator for x in rel)) * lcm(*self.a)
        self.q = tuple(int(x * scale) for x in rel)
        self.w = tuple(self.q[i] // self.a[i] for i in self.ids)
        r = lcm(*self.q)
        self.c = tuple(r // x for x in self.q)
        assert all(self.b[i] * self.w[i] == self.q[i - 1] for i in self.ids)

    def box(self, s):
        return all(0 <= x and (c is None or x <= c)
                   for x, c in zip(s, self.caps))

    def target(self, s, z):
        return tuple(s[i] + self.b[i] * z[i - 1] - self.a[i] * z[i]
                     for i in self.ids)

    def fire(self, s, i):
        x = list(s)
        x[i] -= self.a[i]
        j = (i + 1) % self.n
        x[j] += self.b[j]
        return tuple(x)

    def minimum(self, s, t):
        shifts = tuple(accumulate(self.w[i] * (s[i] - t[i]) for i in self.ids))
        if shifts[-1]:
            return None
        # x == -shift mod q. Combine by generalized CRT.
        x, mod = 0, 1
        for shift, q in zip(shifts, self.q):
            g = gcd(mod, q)
            if (x + shift) % g:
                return None
            step = (-(x + shift) // g * pow(mod // g, -1, q // g)) % (q // g)
            x += mod * step
            mod *= q // g
        x -= (x + min(shifts)) // mod * mod
        z = tuple((x + v) // q for v, q in zip(shifts, self.q))
        assert min(z) >= 0 and self.target(s, z) == t
        return z

    def greedy(self, s, z):
        left = list(z)
        word = []
        while any(left):
            for i in self.ids:
                if left[i] and self.box(t := self.fire(s, i)):
                    left[i] -= 1
                    s = t
                    word.append(i)
                    break
            else:
                return None
        return word

    def compress(self, s, z):
        """Return (word, exponent) blocks or None."""
        goal = self.target(s, z)
        if not self.box(goal):
            return None
        blocks = []
        while True:
            m = [v // c for v, c in zip(z, self.c)]
            levels = sorted({0, *m})
            for low, high in zip(levels, levels[1:]):
                times = high - low - 1
                if times <= 0:
                    continue
                part = [c if h >= high else 0 for h, c in zip(m, self.c)]
                word = self.greedy(s, part)
                if word is None:
                    return None
                blocks.append((word, times))
                z = tuple(v - times * k for v, k in zip(z, part))
                s = self.target(s, [times * k for k in part])
                assert self.box(s) and min(z) >= 0
                break
            else:
                assert max(m) <= self.n
                word = self.greedy(s, z)
                if word is None:
                    return None
                assert len(blocks) <= self.n and self.target(s, z) == goal
                return blocks + [(word, 1)]

    def replay(self, s, z, blocks):
        """Each prefix is affine in the repetition index. Test both ends."""
        counts = [0] * self.n
        start = s
        for word, times in blocks:
            assert times >= 1
            after = s
            for i in word:
                counts[i] += times
                after = self.fire(after, i)
                assert self.box(after)
            s = tuple(x + (times - 1) * (y - x) for x, y in zip(s, after))
            assert self.box(s)
            for i in word:
                s = self.fire(s, i)
                assert self.box(s)
        assert tuple(counts) == z and s == self.target(start, z)
        return s


def brute(ring, s, limit=None):
    """Breadth-first enumeration. Optionally keep bounded counters as states."""
    zero = (0,) * ring.n
    queue = [(s, zero)]
    seen = {s if limit is None else zero}
    for board, z in queue:
        for i in ring.ids:
            if limit is not None and z[i] >= limit:
                continue
            nxt = ring.fire(board, i)
            if not ring.box(nxt):
                continue
            counts = z[:i] + (z[i] + 1,) + z[i + 1:]
            key = nxt if limit is None else counts
            if key not in seen:
                queue.append((nxt, counts))
                seen.add(key)
    return seen


def small():
    free = fixed = 0
    for n in (2, 3):
        for rates in product(product((1, 2), repeat=2), repeat=n):
            if sum(a - b for a, b in rates):
                continue  # For 1,2 only, this is equivalent to unequal products.
            for caps in product((1, 2), repeat=n):
                r = Ring(rates, caps)
                boards = list(product(*(range(c + 1) for c in caps)))
                for s in boards:
                    possible = brute(r, s)
                    for t in boards:
                        z = r.minimum(s, t)
                        blocks = None if z is None else r.compress(s, z)
                        assert (blocks is not None) == (t in possible)
                        if blocks is not None:
                            assert r.replay(s, z, blocks) == t
                        free += 1
                    exact = brute(r, s, 3)
                    for z in product(range(4), repeat=n):
                        blocks = r.compress(s, z)
                        assert (blocks is not None) == (z in exact)
                        if blocks is not None:
                            r.replay(s, z, blocks)
                        fixed += 1
    print(f"free={free} fixed={fixed}")


def large():
    k = 10**100
    rates = [(2, 1), (1, 3), (3, 1), (1, 2)]
    s = (10 * k,) * 4
    for upper in (20 * k, None):
        r = Ring(rates, [upper] * 4)
        z = tuple(h * k * c + i for i, (h, c) in enumerate(zip((1, 3, 2, 1), r.c)))
        blocks = r.compress(s, z)
        assert blocks is not None and len(blocks) >= 3
        end = r.replay(s, z, blocks)
        z0 = r.minimum(s, end)
        assert z0 is not None and z0[0] == 0
        assert r.replay(s, z0, r.compress(s, z0)) == end
        print(f"finite={upper is not None} blocks={len(blocks)} "
              f"letters={sum(len(w) for w, _ in blocks)}")


def witnesses():
    checked = 0
    for n in (2, 3):
        for rates in product(product((1, 2, 3), repeat=2), repeat=n):
            if prod(a for a, _ in rates) != prod(b for _, b in rates):
                continue
            caps = tuple(a + b - gcd(a, b) for a, b in rates)
            r = Ring(rates, caps)
            for i in r.ids:
                s = tuple(a - (j != i) * gcd(a, b)
                          for j, (a, b) in enumerate(rates))
                queue = [s]
                distance = {s: 0}
                for board in queue:
                    for j in r.ids:
                        after = r.fire(board, j)
                        if r.box(after) and after not in distance:
                            queue.append(after)
                            distance[after] = distance[board] + 1
                hits = 0
                for e in r.ids:
                    z = tuple(k - (j == e) for j, k in enumerate(r.c))
                    t = r.target(s, z)
                    if not r.box(t):
                        continue
                    assert r.fire(t, e) == s
                    assert distance[t] == sum(z)
                    assert r.replay(s, z, r.compress(s, z)) == t
                    hits += 1
                assert hits
                checked += hits
    print(f"lower={checked}")


def local():
    cases = 0
    for a, b in product(range(1, 13), repeat=2):
        g = gcd(a, b)
        period = (a + b) // g
        words = set()
        for start in range(0, a + b, g):
            x = start
            out = []
            for _ in range(period):
                out.append(x >= a)
                x += -a if x >= a else b
                assert 0 <= x <= a + b - g
            assert sum(out) == b // g and x == start
            assert out[-1] == (start < b)
            words.add(tuple(out))
            cases += 1
        assert len(words) == period
    print(f"local={cases}")


if __name__ == "__main__":
    small()
    large()
    local()
    witnesses()
