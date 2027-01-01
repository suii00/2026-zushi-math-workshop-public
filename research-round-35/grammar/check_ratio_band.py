"""Check the power chains and the uniform grid refinement in RatioBand.md."""

from bisect import bisect_right


class Chain:
    """Exponents up to initial are inputs. All later additions are recorded."""

    def __init__(self, u, a, m, short=False):
        self.u, self.a = u, a
        self.U = 4*u
        self.initial = a*(2*self.U+2)
        self.b = b = max(1, ((m+1).bit_length()-1)//4)
        self.J = 2*b if short else b*(1 << b)*self.U**2
        self.logB = (1+(m+b-1)//b).bit_length()
        self.rules = {}
        self.high = self.drift = self.slope = 0

    def add(self, x, y):
        z = x+y
        assert self.u*abs(x-y) <= 2*z
        if z > self.initial and z not in self.rules:
            self.rules[z] = x, y
        return z

    def replay(self, targets):
        known = set(range(1, self.initial+1))
        for z, (x, y) in self.rules.items():
            assert x in known and y in known and z == x+y
            assert self.u*abs(x-y) <= 2*z
            known.add(z)
        assert all(t in known for t in targets)

    def double(self, x, j):
        if x << j in self.rules:
            return x << j
        for _ in range(j):
            x = self.add(x, x)
        return x

    def halves(self, x):
        if x <= self.initial or x in self.rules:
            return x
        return self.add(self.halves(x//2), self.halves(x-x//2))

    def plain(self, h, s):
        return self.double(h*self.a, s)

    def tail(self, h, s, v):
        if not v:
            return self.plain(h, s)
        z = h*self.a+v
        for j in range(s):
            z = self.add(z, self.plain(h, j))
        return z

    def digit(self, h, s, j, d):
        """Build h*a*2**s + d*a*2**j by perturbing one branch."""
        b = self.b
        assert j+b <= s and 0 <= d < 1 << b
        w = min(h-self.U, s-b-j)
        z = self.plain(h-w+1, j)
        for k in range(j, s-b-w):
            z = self.add(z, self.plain(self.U, k))
        for i in reversed(range(w)):
            z = self.add(z, self.plain(h-i+1, s-b-i-1))
            self.drift += 1
        line = [self.plain(h, s-b), z]
        for i in range(1, b+1):
            line = [self.add(line[l//2], line[l-l//2]) for l in range((1 << i)+1)]
        assert line[d] == (h*self.a << s) + (d*self.a << j)
        return line[d]

    def pages(self, n, ends, values):
        """Use a balanced tree on n entries given by a run-length list."""
        assert n.bit_count() == 1 and ends[-1] == n and len(ends) == len(values)
        assert all(a < b for a, b in zip([0] + ends, ends))

        def visit(start, size):
            i = bisect_right(ends, start)
            if start+size <= ends[i]:
                return self.double(values[i], size.bit_length()-1)
            half = size//2
            return self.add(visit(start, half), visit(start+half, half))

        return visit(0, n)

    def core(self, k):
        if k in self.rules:
            return k
        a, U, J = self.a, self.U, self.J
        p = (k//(a*U)).bit_length()-1
        s = ((p-self.logB)//J)*J
        if s <= 0:
            return self.halves(k)
        self.high += 1
        M = 1 << (p-s)
        h, r = divmod(k//(a << s), M)
        assert U <= h < 2*U
        rest, v = divmod(k % (a << s), a)
        ends, values = [], []
        for j in range(0, s, self.b):
            d = (rest >> j) % (1 << self.b)
            if d:
                i = len(ends)
                values.append(self.digit(h+(i < r), s, j, d))
                ends.append(i+1)
        i = len(ends)
        values.append(self.tail(h+(i < r), s, v))
        ends.append(i+1)
        if ends[-1] < r:
            ends.append(r)
            values.append(self.plain(h+1, s))
        if ends[-1] < M:
            ends.append(M)
            values.append(self.plain(h, s))
        assert self.pages(M, ends, values) == k
        return k

    def tilt(self, z, s, y):
        a, U = self.a, self.U
        unit = a << s
        T = (z//U).bit_length()-1
        assert U <= T <= U+3 and 0 <= y <= unit
        x = self.core(U*unit+y)
        h, w = divmod(z, 1 << T)
        r = h-U
        rem = w+(2 << r)-2
        for i in range(T):
            bit = rem >> i
            if i < T-1:
                bit &= 1
            c = U + min(i, r) + bit
            assert c <= 2*U+2
            x = self.add(x, self.plain(c, s+i))
            self.slope += 1
        assert x == z*unit+y
        return x

    def variant(self, k, q, v):
        a, U = self.a, self.U
        assert 0 <= v <= q and q > 0
        s = (k//(a*U)).bit_length()-1-(U+2)
        if s < 0:
            return self.halves(q*k+v)
        M = 1 << (q-1).bit_length()
        h, y = divmod(k, a << s)
        z, r = divmod(q*h, M)
        ends = sorted({v, q, r, M} - {0})
        values = [self.tilt(z+(i < r), s, y+(i < v) if i < q else 0)
                  for i in [0] + ends[:-1]]
        assert self.pages(M, ends, values) == q*k+v
        return q*k+v


def chains():
    total = rules = high = drift = slope = 0
    for u in (6, 11):
        for a in (1, 7):
            for short in (False, True):
                m = 320
                chain = Chain(u, a, m, short)
                targets = list(range(1, 2049))
                for j in range(m-2):
                    targets.extend((a << j, (a << (j+1))-1))
                for k in targets:
                    assert chain.core(k) == k
                for j in (0, 5, chain.U+2, chain.U+3, 110, 171):
                    for delta in (-1, 0, 1):
                        k = (a*chain.U << j)+delta
                        for q in (1, 2, 3, 7, 9, 16, 31, 129, 1025):
                            for v in sorted({0, q//2, q}):
                                assert chain.variant(k, q, v) == q*k+v
                                targets.append(q*k+v)
                chain.replay(targets)
                total += len(targets)
                rules += len(chain.rules)
                high += chain.high
                drift += chain.drift
                slope += chain.slope
    assert high and drift and slope
    return total, rules, high, drift, slope


def sparse():
    """Use the actual jump length, with one nonzero digit below the jump."""
    c = Chain(6, 1, 20000)
    k = (c.U << (c.J+c.logB)) + (5 << (c.J-c.b))
    assert k.bit_length() <= 20000 and c.core(k) == k and c.high > 0
    c.replay([k])
    return c.J, k.bit_length(), len(c.rules)


def refinement():
    """All dyadic subintervals and all consecutive cell blocks on small grids."""
    checks = blocks = 0
    for q, h in ((3, 2), (3, 3), (5, 4), (9, 5)):
        D = 1 << (2*q*h*h-1).bit_length()
        for k in (D, D+1, 2*D-1, 3*D+5, D*D+17):
            cells = [i*k//D for i in range(D+1)]
            for j in range(1, D+1):
                options = {j*k//D, (j*k+D-1)//D}
                for i in range(D+1-j):
                    assert cells[i+j]-cells[i] in options
                    blocks += 1
            for level in range(D.bit_length()):
                step = D >> level
                for i in range(0, D, step):
                    x = cells[i+step]-cells[i]
                    if step > 1:
                        left = cells[i+step//2]-cells[i]
                        assert abs(2*left-x) <= 1
                    if x*q*h >= k:
                        assert max(cells[j+1]-cells[j] for j in range(i, i+step))*h <= x
                        checks += 1
    return checks, blocks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print("chains", *chains())
    print("sparse", *sparse())
    print("refine", *refinement())
