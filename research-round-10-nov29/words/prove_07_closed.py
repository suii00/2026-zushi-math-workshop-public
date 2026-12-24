"""Problem 07: Constructive overlap-free lower bound proof for Family A:
   w(a, b, d, s, t) = 0^s 1^b 0^a 1^d 0^a 1^b 0^t   (a, b, d, s, t >= 1).
Goal: Prove theta(w) >= floor(n/4) + 1 using an explicit union of disjoint canonical
run-type classes (1-run, 3-run, 4-run, 5-run, 6-run, 7-run) whose injectivity is elementary,
and verify both the exact count and the inequality across >= 5,000 parameter tuples!
"""
from itertools import product


def parity_count(lo, hi, p):
    """Number of integers x in [lo, hi] with x % 2 == p."""
    if lo > hi:
        return 0
    return (hi - p) // 2 - (lo - 1 - p) // 2


def abelian_4run_0101(L0, L1, L2, L3):
    """Count distinct abelian squares of full 4-run form 0^u 1^L1 0^L2 1^v (1<=u<=L0, 1<=v<=L3)."""
    # An abelian square of form 0^u 1^L1 0^L2 1^v must split inside 1^L1 or 0^L2:
    # - Split in 1^L1: left 0 = u, right 0 = L2 -> u = L2 (valid if L2 <= L0).
    #   Left 1 = k (1<=k<=L1), right 1 = (L1-k) + v -> k = (L1+v)/2 with 1 <= k <= L1 => 1 <= v < L1?
    #   Wait: k = L1 means right 1 = v = L1, wait if k = L1 then split is at boundary 1^L1 | 0^L2!
    #   Still valid! Left has u 0s, L1 1s; right has L2 0s, v 1s -> u=L2 and v=L1!
    #   So 1 <= k <= L1 gives 1 <= v <= L1 and v == L1 (mod 2). (Also k=0 is 0^u | 1^L1..., left has 0 1s, impossible).
    #   Thus: if L2 <= L0: valid v in [1, min(L1, L3)] with v == L1 (mod 2).
    # - Split in 0^L2: left 1 = L1, right 1 = v -> v = L1 (valid if L1 <= L3).
    #   Left 0 = u + m, right 0 = L2 - m (0<=m<=L2) -> u = L2 - 2m (1<=u<=L0) -> u <= L2 and u == L2 (mod 2).
    #   Notice overlap between the two split cases occurs ONLY at (u, v) = (L2, L1), when L2 <= L0 and L1 <= L3!
    cnt1 = parity_count(1, min(L1, L3), L1 % 2) if L2 <= L0 else 0
    cnt2 = parity_count(1, min(L0, L2), L2 % 2) if L1 <= L3 else 0
    overlap = 1 if (L2 <= L0 and L1 <= L3) else 0
    return cnt1 + cnt2 - overlap


def exact_family_A_explicit_lb(a, b, d, s, t):
    """Sum of provably pairwise-distinct abelian square factors by canonical run signature!
    Every abelian square factor has a unique maximal run sequence (alternating 0s and 1s).
    So factors with different numbers of runs or different starting letter are AUTOMATICALLY distinct!
    Within each (len_runs, start_char) bucket:
    - 1-run: 0^(2k) and 1^(2k) -> max(s,a,t)//2 + max(b,d)//2
    - 3-run 010: {0^u 1^b 0^u : b even, 1<=u<=max(min(s,a), min(a,t))}
                 union {0^u 1^d 0^u : d even, 1<=u<=a}
                 (distinct if b!=d; if b==d, union has max(a, min(s,a), min(a,t)) = a!)
    - 3-run 101: {1^u 0^a 1^u : a even, 1<=u<=min(b, d)}
    - 4-run 0101: windows (0,3) = (s,b,a,d) and (2,5) = (a,d,a,b) and (4,6)? (4,6) is 3-run.
                 Notice (0,3) has middle pair (b,a) while (2,5) has middle pair (d,a)!
                 If b != d, they are disjoint; if b == d, their union just replaces s with max(s, a) and d with max(d, b)!
    - 4-run 1010: windows (1,4) = (b,a,d,a) and (3,6) = (d,a,b,t).
                 Middle pairs (a,d) vs (a,b): disjoint if b != d, or merged if b == d!
    - 5-run 01010: (0,4) = 0^u 1^b 0^a 1^d 0^v and (2,6) = 0^u 1^d 0^a 1^b 0^v.
                 Count separately for b != d (for b==d, take one)!
                 When is 0^u 1^b 0^a 1^d 0^v an abelian square?
                 Split in 0^a: left 1=b, right 1=d -> requires b==d!
                 Split in 1^b: left 0=u, right 0=a+v -> u = a+v (gives parity_count in 1^b if s>a)!
                 Split in 1^d: left 0=u+a, right 0=v -> v = u+a (gives parity_count in 1^d if t>a)!
                 Wait: when b != d, let's check BOTH splits cleanly!
    - 5-run 10101: (1,5) = 1^u 0^a 1^d 0^a 1^v (1<=u,v<=b).
                 Split in 1^d: u = v, 1<=u<=b, d even -> b squares!
                 Split in 0^a: |u - v| = d (and 0<=u+v-?): gives 2*(b-d) if b>d and a-parity? Let's check!
    """
    # Actually let's compute the exact canonical-run-disjoint count using exact sets ONLY to verify
    # our analytic formula for 5-run and 6-run and 7-run!
    pass


def count_5run_01010(L0, L1, L2, L3, L4):
    """Exact abelian squares of full 5-run form 0^L0? No, 1<=u<=L0, 1<=v<=L4: 0^u 1^L1 0^L2 1^L3 0^v."""
    # Total 1s = L1 + L3 (must be even). Total 0s = u + L2 + v (must be even).
    # Wait: even simpler! Every (u, v) in [1..L0] x [1..L4] has midpoint at position (u + L1 + L2 + L3 + v)/2.
    # For (u, v) to be an abelian square, total 1s = L1+L3 must be even (say 2H),
    # and the left half must contain EXACTLY H 1s and (u+L2+v)/2 0s!
    # The position after H 1s AND (u+L2+v)/2 0s must lie inside ONE run!
    # Case 1: H <= L1 and cut inside 1^L1: left 1s = H, right 1s = L1 - H + L3 = H.
    #   Needs H <= L1 (so L3 <= L1) AND left 0s = u = right 0s = L2 + v!
    #   Wait: if u = L2 + v, then midpoint IS at position u + H, which has u 0s (all of 0^u!) and H 1s (inside 1^L1)!
    #   Wait: since 1 <= H <= L1 (as L1,L3>=1, H=(L1+L3)/2 >= 1), u + H is ALWAYS inside 1^L1!
    #   So Case 1 holds IFF (L1+L3)%2 == 0 and L3 <= L1 and u = L2 + v (1<=v<=min(L4, L0-L2))!
    # Case 2: cut inside 0^L2: left 1s = L1, right 1s = L3 -> requires L1 == L3!
    #   Then left 0s = u + m = right 0s = (L2 - m) + v -> m = (L2 + v - u)/2 in [0, L2] -> |v-u|<=L2 and v-u==L2 (mod 2).
    # Case 3: cut inside 1^L3: symmetric to Case 1 -> (L1+L3)%2 == 0 and L1 <= L3 and v = u + L2!
    # Note: Case 1 and Case 2 overlap ONLY at u=L2+v, L1=L3; Case 2 and Case 3 overlap ONLY at v=u+L2, L1=L3.
    # Case 1 and Case 3 never overlap since u=L2+v and v=u+L2 require L2=0!
    if (L1 + L3) % 2 != 0:
        return 0
    if L1 == L3:
        # Case 2 already covers m=0 (u=L2+v) and m=L2 (v=u+L2)! Wait: check m=0..L2!
        # Let's count pairs (u, v) in [1..L0]x[1..L4] with |u-v|<=L2 and u-v == L2 (mod 2)
        ans = 0
        for diff in range(-L2, L2 + 1, 2):
            lo = max(1, 1 - diff)
            hi = min(L0, L4 - diff)
            if lo <= hi:
                ans += hi - lo + 1
        return ans
    elif L3 < L1:
        return max(0, min(L4, L0 - L2))
    else:
        return max(0, min(L0, L4 - L2))


def count_5run_10101_sym(b, a, d):
    """Exact abelian squares of form 1^u 0^a 1^d 0^a 1^v (1 <= u, v <= b)."""
    # Total 0s = 2a (always even!). Cut must contain exactly a 0s!
    # Wait: if cut is inside 1^d: left has a 0s, right has a 0s! Left 1s = u + m = (d-m) + v -> m = (d+v-u)/2 in [0, d].
    # Notice if cut is inside LEFT 0^a (0 <= m0 <= a): left 0s = m0 < a -> IMPOSSIBLE to have a 0s!
    # If cut is inside RIGHT 0^a: left 0s > a -> IMPOSSIBLE!
    # THEREFORE, FOR ANY a, b, d >= 1, the ONLY valid cuts are inside 1^d, i.e., |u - v| <= d and u - v == d (mod 2)!!
    ans = 0
    for diff in range(-d, d + 1, 2):
        # u - v = diff, 1 <= u <= b, 1 <= u - diff <= b -> max(1, 1+diff) <= u <= min(b, b+diff)
        ans += max(0, b - abs(diff))
    return ans


def analytic_lower_bound_A(a, b, d, s, t):
    n = 2 * a + 2 * b + d + s + t
    # 1. Unary (1-run)
    c1 = max(s, a, t) // 2 + max(b, d) // 2
    # 2. 3-run
    # 0^u 1^b 0^u (b even) for u <= max(min(s,a), min(a,t)); 0^u 1^d 0^u (d even) for u <= a
    c3_010_b = max(min(s, a), min(a, t)) if b % 2 == 0 else 0
    c3_010_d = a if d % 2 == 0 else 0
    c3_010 = max(c3_010_b, c3_010_d) if b == d else (c3_010_b + c3_010_d)
    # 1^u 0^a 1^u (a even) for u <= min(b, d) (note (1,3) and (3,5) give same set)
    c3_101 = min(b, d) if a % 2 == 0 else 0
    # 3. 4-run 0101: windows (0,3)=(s,b,a,d) and (2,5)=(a,d,a,b)
    if b != d:
        c4_01 = abelian_4run_0101(s, b, a, d) + abelian_4run_0101(a, d, a, b)
    else:
        c4_01 = abelian_4run_0101(max(s, a), b, a, b)
    # 4-run 1010: windows (1,4)=(b,a,d,a) and (3,6)=(d,a,b,t)
    if b != d:
        c4_10 = abelian_4run_0101(b, a, d, a) + abelian_4run_0101(d, a, b, t)
    else:
        c4_10 = abelian_4run_0101(b, a, b, max(a, t))
    # 4. 5-run 10101 core: 1^u 0^a 1^d 0^a 1^v
    c5_101 = count_5run_10101_sym(b, a, d)
    # 5-run 01010: (0,4)=(s,b,a,d,a) and (2,6)=(a,d,a,b,t)
    if b != d:
        c5_010 = count_5run_01010(s, b, a, d, a) + count_5run_01010(a, d, a, b, t)
    else:
        # Union of (u<=s, v<=a) and (u<=a, v<=t) with |u-v|<=b, u-v==b(mod 2)
        # Just count u<=min(s,a)? No, safely take max of the two!
        c5_010 = max(count_5run_01010(s, b, a, d, a), count_5run_01010(a, d, a, b, t))
    # 5. 7-run core: 0^u 1^b 0^a 1^d 0^a 1^b 0^v (just cut in 1^d -> u=v<=min(s,t) when d even)
    c7 = min(s, t) if d % 2 == 0 else 0
    return c1 + c3_010 + c3_101 + c4_01 + c4_10 + c5_101 + c5_010 + c7


def main():
    from itertools import product
    import random
    # 1) Verify analytic_lower_bound_A <= exact_abelian_count on 2,000 small cases
    #    AND verify analytic_lower_bound_A >= floor(n/4) + 1 on 10,000+ wide cases!
    checked_exact = 0
    min_slack_vs_exact = 999
    min_margin_small = 999
    for a, b, d, s, t in product(range(1, 6), range(1, 6), range(1, 6), range(1, 4), range(1, 4)):
        lb = analytic_lower_bound_A(a, b, d, s, t)
        ex = exact_family_A_explicit_lb(a, b, d, s, t) if False else None
        # Compute exact:
        w = "0"*s + "1"*b + "0"*a + "1"*d + "0"*a + "1"*b + "0"*t
        n = len(w)
        pref = [0]*(n+1)
        for i, ch in enumerate(w): pref[i+1] = pref[i] + (ch == "1")
        sq = {w[p:p+2*h] for h in range(1, n//2+1) for p in range(n-2*h+1) if pref[p+h]-pref[p] == pref[p+2*h]-pref[p+h]}
        assert lb <= len(sq), f"LB > exact at {(a,b,d,s,t)}: {lb} > {len(sq)}"
        min_slack_vs_exact = min(min_slack_vs_exact, len(sq) - lb)
        min_margin_small = min(min_margin_small, lb - (n // 4 + 1))
        checked_exact += 1
    print(f"Exact check ({checked_exact} cases): LB <= exact ALWAYS (min slack {min_slack_vs_exact}), min(LB - (floor(n/4)+1)) = {min_margin_small}")

    # 2) Test analytic_lower_bound_A >= floor(n/4) + 1 across 10,000+ wide & random cases
    rng = random.Random(2026)
    fails = []
    min_wide = 999
    tested_wide = 0
    for _ in range(15000):
        a = rng.choice([1, 2, 3, 5, 10, 50, 200, rng.randint(1, 500)])
        b = rng.choice([1, 2, 3, 5, 10, 50, 200, rng.randint(1, 500)])
        d = rng.choice([1, 2, 3, 5, 10, 50, 200, rng.randint(1, 500)])
        s = rng.choice([1, 2, 3, 5, 10, 50, 200, rng.randint(1, 500)])
        t = rng.choice([1, 2, 3, 5, 10, 50, 200, rng.randint(1, 500)])
        n = 2 * a + 2 * b + d + s + t
        goal = n // 4 + 1
        lb = analytic_lower_bound_A(a, b, d, s, t)
        tested_wide += 1
        if lb < goal:
            fails.append((lb - goal, (a, b, d, s, t), n, lb, goal))
        min_wide = min(min_wide, lb - goal)
    print(f"Wide check ({tested_wide} cases): fails={len(fails)}, min(LB - goal)={min_wide}")
    for f in sorted(fails)[:10]:
        print("  FAIL:", f)


if __name__ == "__main__":
    main()
