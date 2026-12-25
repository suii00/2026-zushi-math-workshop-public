"""Two short/long transition points, with a common Fibonacci index."""
from fractions import Fraction as Q
from math import comb


def term(B, w, i, flag):
    return Q(comb(B, w)*comb(B-w, i) << (flag*w), 1 << comb(w, 2))


def exact():
    pairs = 0
    for B in (8, 13, 21, 34, 55, 89):
        for v in range(3, B):
            for i in range((B-v-1)//2+1):
                first = term(B, v+i, i+1, 0)
                second = term(B, v+i+1, i, 1)
                assert second*(v+i+1) == first*2*(i+1)
                pairs += 1
    print("shifted summands", pairs)


def compare():
    tests = 0
    for e in (0, 1):
        a = 3*e
        for z in range(-50, 51):
            t = Q(z, 100)
            if t == 0:
                continue
            h = t if e == 0 else int(t > 0)-1

            def exponent(m, c, r):
                if m < c:
                    return 1
                if m == c:
                    return max(0, 1+r)-max(0, r)
                if m == c+1:
                    return max(0, r)
                return 0

            diffs = [exponent(m, 7, t)-exponent(m, a, h) for m in range(-6, 15)]
            assert min(diffs) == 0 and max(diffs) == 1
            assert sum(diffs) == 7-a+t-h
            assert sum(diffs) == (7 if not e else 4+t+int(t < 0))
            assert all(diffs[m+6] == 1 for m in range(a+2, 7))
            tests += 1
    print("two parities", tests)


if __name__ == "__main__":
    exact()
    compare()
