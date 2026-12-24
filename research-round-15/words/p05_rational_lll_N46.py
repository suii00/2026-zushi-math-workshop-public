"""Problem 05 (Round 12):
1) Pure-Weierstrass exact rational (fractions.Fraction, zero float/exp/log) proof of explicit
   threshold N(4) = 46 for Theorem D05 (existence of infinite 4-ary word avoiding all shuffle
   squares of semi-length n >= 46).
2) Exact enumeration of |S_3(n)| for n = 1..5 and finite ternary avoidance probes."""
from fractions import Fraction
import math


def p4_exact(n):
    num = sum(math.comb(n, p) ** 2 * (3 ** p) * (4 ** (n - p)) for p in range(n + 1))
    return Fraction(num, 16 ** n)


def verify_rational_N4(N=46, c=Fraction(1, 20), theta=Fraction(451, 500)):
    # Bukh-Zhou bound: p4_exact(n) <= ((7 + 4*sqrt(3))/16)^n < q^n for q = 4353/5000 = 0.8706
    q = Fraction(4353, 5000)
    assert (16 * q - 7) ** 2 > 48, "Rational upper bound q check failed"
    tN = theta ** N
    S0 = c * tN / (1 - theta)
    S1 = c * tN * (Fraction(2 * N - 1) / (1 - theta) + 2 * theta / ((1 - theta) ** 2))
    assert S0 < 1 and S1 < 1
    A_lb = (1 - S0) ** 2  # Weierstrass: prod_{m>=N} (1 - x_m)^2 >= (1 - S0)^2
    B_lb = 1 - S1         # Weierstrass: prod_{m>=N} (1 - x_m)^(2m-1) >= 1 - S1
    r = theta * A_lb
    assert q < r
    rhs = c * B_lb * (r ** N)
    tail_n = None
    for n in range(N, 200):
        assert p4_exact(n) <= rhs, f"LLL inequality failed at n={n}"
        if q ** n <= rhs:
            tail_n = n
            break
        rhs *= r
    assert tail_n is not None
    # For all n >= tail_n: p4_exact(n) <= q^n = q^tail_n * q^(n-tail_n) <= rhs(tail_n) * r^(n-tail_n) = rhs(n)
    print(
        f"EXACT RATIONAL PROOF (ZERO FLOATS): Theorem D05 holds for N(4) = {N} "
        f"(c={c}, theta={theta}, table {N}..{tail_n}, pure rational tail q={q} for n>{tail_n}, "
        f"S0={float(S0):.6f}, S1={float(S1):.6f}, r={float(r):.6f} > q={float(q):.6f})."
    )


def is_shuffle_square(w):
    m = len(w)
    if m % 2 != 0:
        return False
    h = m // 2
    # Quick parity check
    for ch in set(w):
        if w.count(ch) % 2 != 0:
            return False
    # Exact DP: states are pairs (i, j) with i+j = k representing matched prefixes of twin1 and twin2
    # Wait: track set of (prefix_of_twin1, prefix_of_twin2) where one is a prefix of the other!
    # Simpler: track pairs (excess_string, which_ahead) -> at most small branching for n<=5!
    states = {("", 0)}  # (unmatched buffer, 0=equal, 1=twin1 ahead, 2=twin2 ahead)
    for ch in w:
        nxt = set()
        for buf, who in states:
            if who == 0:
                nxt.add((ch, 1))
                nxt.add((ch, 2))
            elif who == 1:
                if len(buf) < h:
                    nxt.add((buf + ch, 1))
                if buf[0] == ch:
                    nb = buf[1:]
                    nxt.add((nb, 1 if nb else 0))
            else:
                if len(buf) < h:
                    nxt.add((buf + ch, 2))
                if buf[0] == ch:
                    nb = buf[1:]
                    nxt.add((nb, 2 if nb else 0))
        states = nxt
        if not states:
            return False
    return ("", 0) in states


def count_S3(max_n=5):
    from itertools import product
    # Use symmetry: fix first letter = '0' (multiply by 3)
    res = []
    for n in range(1, max_n + 1):
        cnt = 0
        for tail in product("012", repeat=2 * n - 1):
            w = "0" + "".join(tail)
            if is_shuffle_square(w):
                cnt += 1
        total = 3 * cnt
        ratio = total / (3 ** (2 * n))
        res.append((n, total, ratio))
        print(f"  |S_3({n})| = {total} (density {ratio:.6f})")
    assert [x[1] for x in res] == [3, 15, 93, 621, 4425]


def probe_k3_avoid(min_semi, target_len=60):
    w = []
    steps = 0
    # Iterative DFS avoiding shuffle squares of semi-length >= min_semi
    stack = [0]  # next letter choice at current depth
    while len(w) < target_len and stack:
        ch = stack[-1]
        if ch == 3:
            stack.pop()
            if w:
                w.pop()
            continue
        stack[-1] = ch + 1
        w.append(str(ch))
        steps += 1
        ok = True
        L = len(w)
        s = "".join(w)
        for h in range(min_semi, L // 2 + 1):
            if is_shuffle_square(s[L - 2 * h:]):
                ok = False
                break
        if ok:
            stack.append(0)
        else:
            w.pop()
    assert len(w) == target_len
    print(f"  k=3 avoid semi-length >= {min_semi}: reached len={len(w)} in {steps} steps, prefix={''.join(w[:40])}")


def main():
    verify_rational_N4()
    print("Exact |S_3(n)| for n=1..5:")
    count_S3(5)
    print("Ternary k=3 long-factor avoidance probes:")
    probe_k3_avoid(2, 60)
    probe_k3_avoid(3, 60)


if __name__ == "__main__":
    main()
