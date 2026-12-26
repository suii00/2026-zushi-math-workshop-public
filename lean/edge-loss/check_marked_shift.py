"""Rational tests for MarkedShift. No numerical normal approximation is used."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb


def vertices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b


def missing(m):
    return m*(m-1)//2


def terms(m, c, w):
    """Exact finite error bounds before any asymptotic simplifications."""
    p = Fraction(1, 1 << missing(w+1))
    lam = comb(m, w+1)*p
    mu = Fraction(comb(m-c, w), 1 << missing(w))
    # For independent S of size w+1, other (w+1)-sets sharing an edge.
    overlap = sum(Fraction(comb(w+1, i)*comb(m-w-1, w+1-i),
                           1 << (missing(w+1)-missing(i))) for i in range(2, w+1)
                  if m > w)
    # For independent I of size w, (w+1)-sets sharing an edge.
    blocked = sum(Fraction(comb(w, i)*comb(m-w, w+1-i),
                           1 << (missing(w+1)-missing(i))) for i in range(2, w+1))
    # For q in I, (w+1)-sets containing q.
    degree = sum(Fraction(comb(w-1, i-1)*comb(m-w, w+1-i),
                          1 << (missing(w+1)-missing(i))) for i in range(1, w+1))
    # Other size-w candidates avoiding C.
    double = sum(Fraction(comb(w, i)*comb(m-c-w, w-i),
                          1 << (missing(w)-missing(i))) for i in range(w))
    lower = 1-blocked-double/2
    eps = max(lam*p/(1-p)+blocked+double/2, lam*overlap+mu/2)
    return p, lam, mu, overlap, blocked, degree, double, lower, eps


def exp_neg(a):
    """Odd and even Taylor truncations bound exp(-a) by the remainder sign."""
    term = total = Fraction(1)
    for i in range(1, 129):
        term *= -a/i
        total += term
    assert total > total-term > 0 or a == 0
    return total-term, total


def test(m):
    edges = list(combinations(range(m), 2))

    def fresh():
        return [0, 0, 0, [0]*(m+1), [0]*(m+1)]

    data = defaultdict(fresh)
    pairs = actions = 0
    freq = [0]*(m+1)
    for mask in range(1 << len(edges)):
        a = [0]*m
        for bit in vertices(mask):
            i, j = edges[bit]
            a[i] |= 1 << j
            a[j] |= 1 << i
        deg = [v.bit_count() for v in a]
        sets = [0]
        for i in range(m):
            sets += [s | 1 << i for s in sets if not a[i] & s]
        w = max(s.bit_count() for s in sets)
        freq[w] += 1
        top = [s for s in sets if s.bit_count() == w]
        forced = (1 << m)-1
        for s in top:
            forced &= s

        # Regard the graph as R. Remove the designated entrance i.
        eligible = list(vertices(forced))
        for i in eligible:
            best = max(s.bit_count() for s in sets if not s >> i & 1)
            assert best == w-1
            core = (1 << m)-1
            for s in sets:
                if not s >> i & 1 and not s & a[i] and s.bit_count() == best:
                    core &= s
            assert core | 1 << i == forced
            assert not core & a[i]
            actions += sum(m-max(deg[i], deg[j]) for j in vertices(core))
        pairs += sum(comb(sum(deg[i] <= k for i in eligible), 2) for k in range(m))

        # Regard the graph instead as Q. Group by w and initial interval C.
        for c in range(m-w+1):
            ys = [s for s in top if s >> c << c == s]
            if not ys:
                continue
            row = data[c, w]
            y = len(ys)
            row[0] += 1
            row[1] += y
            row[2] += y*(y-1)
            common = (1 << m)-1
            for s in ys:
                common &= s
                for q in vertices(s):
                    row[3][deg[q]] += 1
            for q in vertices(common):
                row[4][deg[q]] += 1
    assert 2*pairs == actions
    size = 1 << len(edges)
    assert sum(freq) == size and len(data) == m*(m+1)//2
    ratio = nontrivial = multiple = 0
    for (c, w), (n, y, y2, z, b) in data.items():
        p, lam, mu, ov, bl, rho, eta, lower, eps = terms(m, c, w)
        a0 = sum(freq[:w+1])
        actual = Fraction(n, size)
        assert (1-p)**comb(m, w+1) <= Fraction(a0, size)
        assert Fraction(a0, size) <= (1-max(0, 1-ov)*p)**comb(m, w+1)
        assert mu*(1-bl) <= Fraction(y, a0) <= mu
        assert Fraction(y2, a0) <= mu*eta
        assert mu*lower <= Fraction(n, a0) <= mu
        if eps < 1:
            lo, hi = exp_neg(lam)
            lmu, hmu = exp_neg(mu)
            assert (1-eps)*hi*(1-lmu) <= actual
            assert actual*(1-eps) <= lo*(1-hmu)
            ratio += 1
        t = m-w
        assert sum(z) == w*y
        assert sum(abs(Fraction(v, w*y)-Fraction(comb(t, k), 1 << t))
                   for k, v in enumerate(z)) <= 2*rho
        multiple += y2 > 0
        nontrivial += lower > rho+eta
        cdf = raw = want = 0
        for k in range(m+1):
            cdf += Fraction(comb(t, k), 1 << t)
            raw += z[k]
            want += b[k]
            assert 0 <= raw-want <= w*y2
            diff = abs(Fraction(want, n*w)-cdf)
            assert diff <= (y*rho+y2)/n
            assert diff*lower <= rho+eta
    print("M", m, "pairs", pairs, "marked", actions, "groups", len(data),
          "nonunique", multiple, "ratio", ratio, "degree", nontrivial)


def shift(m):
    def pmf(n):
        r = [1]
        for k in range(n):
            r.append(r[-1]*(n-k)//(k+1))
        return r
    p = pmf(m)
    count = 0
    for w in range(1, min(m, 20)):
        b = [a << w for a in pmf(m-w)]
        first = second = 0
        for k in range(-w-2, m+1):
            t = k+w+2
            if t < len(b):
                first += b[t]
            pk = p[k] if k >= 0 else 0
            second += pk
            if k < 0:
                continue
            err = abs(2*(first-second)-(3*w+4)*pk)
            assert 2*(m-w+1)*err <= (9*w*w+29*w+24)*(1 << m)
            count += 1
    print("shift M", m, "tested", count)


def central(j):
    a, b = 0, 1
    for _ in range(j):
        a, b = b, a+b
    m = (2*a+1)//3
    n = m+j+3
    c = m//2
    assert c <= a-m
    x = (n-1).bit_length()
    w = 1
    while comb(m, w+1) > x*(1 << missing(w+1)):
        w += 1
    *_, rho, eta, lower, eps = terms(m, c, w)
    # The displayed rationals concern the true probabilities, without enumerating Q.
    print("j", j, "w", w, "eps", format(float(eps), ".6g"),
          "degree error", format(float(w*(rho+eta)/lower), ".6g") if lower > 0 else "n/a")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    for m in (3, 4, 5, 6):
        test(m)
    for m in (30, 100, 1000, 5000):
        shift(m)
    for j in (28, 36, 44, 52, 80, 100):
        central(j)
