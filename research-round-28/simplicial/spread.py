"""Arithmetic and matching checks for the distribution of dyadic periods."""
from functools import lru_cache
from math import gcd


def total(n):
    return sum((1 << k) * (((n >> k)+1) >> 1) for k in range(1, n.bit_length()))


def periods(limit):
    for n in range(2, limit+1):
        arith = sum((j+1) << (j-1) for j in range(1, n.bit_length()) if n >> j & 1)
        assert arith == total(n)
        # Passing from 1 directly to 4 contributes 3 at the first threshold.
        t = ((n >> 1)+1) >> 1
        assert arith+t == 3*t+sum((1 << k)*(((n >> k)+1) >> 1)
                                    for k in range(2, n.bit_length()))
    print("threshold identities", limit-1)
    for d in (17, 65, 257, 1025, 4097):
        n = d-1
        print("D", d, "total lower bound", d+total(n)+(((n >> 1)+1) >> 1))


def optimum(period, gap, k):
    # Select disjoint pairs {u,u+gap} off the forbidden class 0 mod k.
    full = (1 << period)-1
    for i in range(0, period, k):
        full ^= 1 << i

    @lru_cache(None)
    def best(free):
        if not free:
            return 0
        bit = free & -free
        u = bit.bit_length()-1
        rest = free ^ bit
        score = best(rest)
        for v in {(u-gap) % period, (u+gap) % period}:
            if rest >> v & 1:
                score = max(score, 1 + best(rest ^ (1 << v)))
        return score
    return best(full)


def cycles():
    tests = 0
    for period in range(1, 25):
        for gap in range(1, period+1):
            for j in range((period & -period).bit_length()):
                k = 1 << j
                if gap % k:
                    expected = period//2-period//k
                else:
                    q = period//gcd(period, gap)
                    expected = (period-period//k)//q * (q//2)
                assert optimum(period, gap, k) == expected
                tests += 1
    print("matching tests", tests)


if __name__ == "__main__":
    periods(65536)
    cycles()
