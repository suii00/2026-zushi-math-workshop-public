"""Exact checks for the two head probabilities, using integers only.

No value of a probability is certified here.  The last numbers are the
binary orders of the finite sums R, not the orders of probabilities.
"""
from math import comb


def fib(j):
    a, b = 0, 1
    for _ in range(j):
        a, b = b, a + b
    return a


def count_small():
    """Check two ways of choosing a set and the ports at threshold h=w-s."""
    count = 0
    for m in range(5, 41):
        for w in range(1, m):
            for k in range(m - w + 1):
                for a in range(w + 1):
                    c = k + a
                    assert comb(m, c) * comb(c, a) * comb(m-c, w-a) == (
                        comb(m, w) * comb(w, a) * comb(m-w, k))
                    count += 1
    print("contact identities:", count)

    count = 0
    for m in range(5, 41):
        for w in range(1, m):
            for s in range(min(w, m-w) + 1):
                by_eps = [0, 0]
                for c in range(2, m + 1):
                    for a in range(min(c, w) + 1):
                        eps = int(a > 0)
                        if c-a <= s+1-eps:
                            by_eps[eps] += comb(m, c) * comb(c, a) * comb(m-c, w-a)
                assert by_eps[0] == comb(m, w) * sum(
                    comb(m-w, k) for k in range(2, s + 2))
                assert by_eps[1] == comb(m, w) * (
                    (2**w - 1) * sum(comb(m-w, k) for k in range(s + 1)) - w)
                count += 1
    print("offset identities:", count)


def at_least_cutoff(b, w):
    return b * comb(b, w)**2 >= 1 << (w * (w-1))


def cutoff(b):
    lo, hi = 0, 3 * b.bit_length()
    assert hi < b and not at_least_cutoff(b, hi)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if at_least_cutoff(b, mid):
            lo = mid
        else:
            hi = mid
    return lo


def floor_log2_ratio(x, y):
    k = x.bit_length() - y.bit_length()
    if x << max(-k, 0) < y << max(k, 0):
        k -= 1
    return k


def check_switch(j):
    b = fib(j)
    v = cutoff(b)
    assert at_least_cutoff(b, v) and not at_least_cutoff(b, v+1)
    n = b+j+11+v
    # p=j+1 in a three-integer window. The Lucas number equals
    # phi^j + (-phi)^(-j). Bound the second term in absolute value by 1.
    for delta in [-1, 0, 1]:
        r = n+delta-6
        assert (2*fib(j+1)-b+1)**2 < 5*r*r < (2*fib(j+2)-fib(j+1)-1)**2
        assert n+delta-j-9-b-1 == v+1+delta
    h = v+1
    max_s = 24
    largest = h+max_s
    exp = largest * (largest-1) // 2
    total = 0
    prev = 0
    for s in range(max_s + 1):
        w = h+s
        term = comb(b, w) * comb(b-w, s) << (exp+w-w*(w-1)//2)
        if s:
            assert (term * w * s << (w-2)) == (
                prev * (b-w-s+2) * (b-w-s+1))
        total += term
        prev = term
    k = floor_log2_ratio(total, b << exp)
    # The ratios decrease. Bound the rest of the sum by a geometric series.
    w, s = largest, max_s
    num = (b-w-s)*(b-w-s-1)
    den = (w+1)*(s+1) << (w-1)
    assert num < den
    upper = total * (den-num) + prev*num
    assert floor_log2_ratio(upper, (b << exp)*(den-num)) == k
    return v, k


if __name__ == "__main__":
    count_small()
    print("j v floor(log2 R)")
    for index in [30, 40, 50, 63, 80, 89, 108, 125, 156, 192]:
        print(index, *check_switch(index))
