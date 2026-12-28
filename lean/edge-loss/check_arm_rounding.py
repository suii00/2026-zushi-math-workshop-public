"""Checking the one-centre approximation and the polynomial-period formula."""
from fractions import Fraction
from itertools import combinations_with_replacement, product
from random import Random

from check_mixed_spider import predict, prices


def continuous(v):
    o = sum(c for n, c in v.items() if n % 2)
    s = sum(v.values())
    p = 3*o-s
    lower = [Fraction(o), Fraction(p, 3)]
    for i, b in enumerate((s, p)):
        x = 0
        for n in sorted(t for t in v if t % 2):
            cost = prices(n)[i]
            lower.append(x+Fraction(b, cost))
            b -= v[n]*cost
            x += v[n]
    return min(lower)


def mixed():
    samples = diff = sharp = 0

    def check(v):
        nonlocal samples, diff, sharp
        ns = [n for n, c in v.items() for _ in range(c)]
        a = sum(n//2 for n in ns)+continuous(v)
        x, f = predict(ns)
        lo = a.numerator//a.denominator
        hi = -(-a.numerator//a.denominator)
        assert lo <= f <= hi and lo-1 <= x <= f and f-x <= 2
        gain = lo-sum(n//2 for n in ns)
        odd = sorted(n for n in ns if n % 2)
        slack = 3*len(odd)-len(ns)-(
            3*gain if gain<0 else sum(prices(n)[1] for n in odd[:gain]))
        assert (f-x == 2) == (x == lo-1) == (slack == 1)
        diff += f-x == 2
        sharp += x == lo-1
        samples += 1

    for n in (7, 9, 11, 13):
        for e in (6, 8):
            for i, j in product(range(80), repeat=2):
                if i+j >= 3:
                    check({n: i, e: j})
    rng = Random(284)
    for _ in range(5000):
        v = {i: rng.randrange(51) for i in range(6, 18)}
        check(v)
    print("mixed", samples, "gap 2", diff, "below floor", sharp)


def period(tab):
    return next(i for i in range(1, len(tab)+1)
                if all(tab[j] == tab[(j+i) % len(tab)] for j in range(len(tab))))


def examples():
    cases = 0
    for count in range(1, 7):
        for base in combinations_with_replacement(range(6, 11), count):
            mult = {n: base.count(n) for n in set(base)}
            for a, b in [(1, 0), (0, 1), (1, 1), (2, 3)]:
                slope = continuous(mult)+sum(n//2 for n in base)
                m = slope.denominator
                tab, xerr, ferr = [], [], []
                for i in range(64, 64+2*m):
                    c = a*i + b*i*i
                    target = c*slope
                    # Work directly with the multiplicities for large i.
                    h = continuous({n: v*c for n, v in mult.items()})
                    assert target == h+c*sum(n//2 for n in base)
                    odd = [n for n in base if n % 2]
                    p = (3*len(odd)-count)*c

                    def g(cap, balance):
                        if balance < 0:
                            return balance//3 - int(balance % 3 == 1)
                        used = 0
                        for n in odd:
                            q, r = prices(n)[:2]
                            number = min(c, cap//q, balance//r)
                            used += number
                            cap -= q*number
                            balance -= r*number
                            if number < c:
                                break
                        return used-int(balance == 1)
                    x = g(c*count, p)
                    f = (p+2)//3 if p <= 0 else 1+g(c*count-2, p-1)
                    tab.append(target % 1)
                    xerr.append(x-h)
                    ferr.append(f-h)
                assert period(tab) == period(xerr) == period(ferr)
                cases += 1
    print("polynomials", cases)


if __name__ == "__main__":
    assert __debug__
    mixed()
    examples()
