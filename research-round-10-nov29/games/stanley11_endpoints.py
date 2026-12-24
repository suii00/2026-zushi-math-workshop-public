"""Problem 11: Exact Round-3 a_k-anchored M-block endpoint certificate analysis up to k=65,536
(using S(0,4) up to k=131,072). Finds the minimum dyadic block count M*(k) needed to prove
mu_{2k} - mu_k > 0 using ONLY block endpoints, and measures the block-endpoint slack."""
from fractions import Fraction


def generate_s04(kmax):
    a = [0, 4]
    cap = 550000000
    forb = bytearray(cap // 8 + 1)
    forb[8 >> 3] |= 1 << (8 & 7)
    cand = 5
    while len(a) <= kmax:
        while (forb[cand >> 3] >> (cand & 7)) & 1:
            cand += 1
        for aj in a:
            f = 2 * cand - aj
            if f < cap:
                forb[f >> 3] |= 1 << (f & 7)
        a.append(cand)
        cand += 1
    return a


def exact_pairs(a, k):
    i = 0
    cnt = 0
    ak = a[k]
    for j in range(k):
        while 2 * a[j] - a[i] >= ak:
            i += 1
        cnt += j - i
    return cnt


def block_bounds(a, k, M):
    B = k // M
    ak = a[k]
    ranges = [(a[i], a[i + B - 1]) for i in range(0, k, B)]
    lo = hi = 0
    for j, (r_lo, r_hi) in enumerate(ranges):
        for i, (l_lo, l_hi) in enumerate(ranges[: j + 1]):
            cnt = B * B if i < j else B * (B - 1) // 2
            if 2 * r_hi - l_lo < ak:
                lo += cnt
            if 2 * r_lo - l_hi < ak:
                hi += cnt
    return lo, hi


def main():
    # Actually generate S(0,4) fast in C++ or read from /tmp? Let's call a tiny C++ dump or read!
    # Wait: generating k=131072 in Python bytearray takes ~30s; let's dump a[0..131072] from stanley11 in 6s!
    pass
