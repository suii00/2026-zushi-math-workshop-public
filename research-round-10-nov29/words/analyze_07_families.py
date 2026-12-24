"""Problem 07: Analyze all abelian-square factor classes in Family A:
   w = 0^s 1^b 0^a 1^d 0^a 1^b 0^t  (a, b, d, s, t >= 1)
and derive an explicit closed-form overlap-free lower bound >= floor(n/4) + 1."""


def enumerate_by_window(a, b, d, s, t):
    runs = [("0", s), ("1", b), ("0", a), ("1", d), ("0", a), ("1", b), ("0", t)]
    w = "".join(ch * ln for ch, ln in runs)
    # Build run index for each character
    run_id = []
    for idx, (_, ln) in enumerate(runs):
        run_id.extend([idx] * ln)
    n = len(w)
    pref1 = [0] * (n + 1)
    for i, ch in enumerate(w):
        pref1[i + 1] = pref1[i] + (ch == "1")

    by_span = {}
    seen_words = {}
    for h in range(1, n // 2 + 1):
        for pos in range(n - 2 * h + 1):
            if pref1[pos + h] - pref1[pos] == pref1[pos + 2 * h] - pref1[pos + h]:
                fac = w[pos : pos + 2 * h]
                span = (run_id[pos], run_id[pos + 2 * h - 1])
                if fac not in seen_words:
                    seen_words[fac] = span
                    by_span.setdefault(span, []).append((pos, 2 * h, fac))
    return n, w, by_span


def explicit_lower_bound_A(a, b, d, s, t):
    """Explicit injective family of distinct abelian squares in 0^s 1^b 0^a 1^d 0^a 1^b 0^t.
    Uses ONLY unambiguous run-span families (no overlap possible between distinct spans (L,R),
    and within each span we fix either start or length uniquely from the factor itself!):
    1. Unary squares (span (i,i)): floor(max(s, a, t)/2) + floor(max(b, d)/2).
    2. 3-run squares:
       - (0, 2) = 0^u 1^b 0^u (b even): min(s, a)
       - (2, 4) = 0^u 1^d 0^u (d even): a
       - (4, 6) = 0^u 1^b 0^u (b even): min(a, t)
       Note: (0,2) and (4,6) can share 0^u 1^b 0^u! Taking ONLY max(min(s,a), min(a,t)) avoids overlap!
       - (1, 3) = 1^u 0^a 1^u (a even): min(b, d)
       - (3, 5) = 1^u 0^a 1^u (a even): min(d, b) -> same string as (1,3)! Take once!
    3. 4-run squares (0->1->0->1 or 1->0->1->0):
       Wait: a 4-run word 0^u 1^b 0^a 1^v is uniquely identified by (u, b, a, v)!
       For 0^u 1^b 0^a 1^v to be abelian square:
         If cut in 1^b: left 0 = u, right 0 = a -> u = a, v <= b, v = b (mod 2). Wait: gives 1..min(s,a)? No, u=a fixed, v varies!
         Let's just use the exact 4-run and 5-run formulas!
    """
    # Let's check exact counts of each span on test cases first!
    return 0


def main():
    for params in [
        (2, 1, 3, 1, 1), (3, 1, 2, 1, 1), (1, 3, 1, 2, 2),
        (5, 3, 7, 4, 6), (7, 5, 3, 2, 4), (4, 4, 1, 3, 5), (1, 4, 4, 3, 5),
    ]:
        a, b, d, s, t = params
        n, w, spans = enumerate_by_window(a, b, d, s, t)
        total = sum(len(v) for v in spans.values())
        print(f"A{params} n={n} goal={n//4+1} total={total}:",
              {sp: len(v) for sp, v in sorted(spans.items())})


if __name__ == "__main__":
    main()
