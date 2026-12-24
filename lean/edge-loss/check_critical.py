"""Exact one-step counts and numerical checks of the Gaussian coefficient."""
from collections import Counter
from math import erfc, exp, log, pi, sqrt
from check_flux import cores
from check_multiplicity import fib


def levels(m):
    full = (1 << m)-1
    groups = pairs = 0
    for edges in cores(m):
        ids = [s for s in range(full+1) if all(s & e != e for e in edges)]
        w = max(map(int.bit_count, ids))
        big = [s for s in ids if s.bit_count() == w]
        a = [min((s & t).bit_count() for t in big) for s in range(full+1)]
        up, down = Counter(), Counter()
        for s, val in enumerate(a):
            c = s.bit_count()
            lost = 0
            for i in range(m):
                bit = 1 << i
                if s & bit:
                    if a[s ^ bit] == val:
                        down[c-1, val] += 1
                elif a[s | bit] == val:
                    up[c, val] += 1
                else:
                    lost += 1
            assert lost <= w
        assert up == down
        groups += len(up)
        pairs += sum(up.values())
    return groups, pairs


def ratio(m, k):
    # Recurrence for Pr(Y<=k)/Pr(Y=k), starting at the right endpoint.
    total = term = 1.0
    for i in range(k, 0, -1):
        term *= i/(m-i+1)
        total += term
        if i < m/2 and term < 1e-20*total:
            break
    return 1/total


def check(j):
    f = fib(j)
    base = 2*f/3
    errors = []
    for v in (-2, 0, 2, sqrt(log(base))):
        m = round(base-v*sqrt(base)/3)
        n = m+j+3
        assert fib(j-1) < n < f
        z = 2*(f-1.5*m)/sqrt(m)
        approx = 2*exp(-z*z/2)/sqrt(2*pi*m)/(.5*erfc(-z/sqrt(2)))
        for offset in (0, round(2*log(n, 2))):
            errors.append(abs(ratio(m, f-m+offset)/approx-1))
    return max(errors)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for m in (4, 5):
        print(m, levels(m))
    for j in (28, 36, 44, 52):
        print(j, round(check(j), 7))
