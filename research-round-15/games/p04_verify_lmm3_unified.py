"""Problem 04 (Round 12): Independent brute-force verification of the unified scaled theorem
for Larsson-Manabe-Miyadera (arXiv:2605.14321v1) Conjecture 3(b) & 3(iii) over
S = {a, (2n+1)a, (2n+2d+1)a}, plus diagnostic check on Conjecture 3(a) S = {1, 2n, 2n+1}."""


def mex(vals):
    m = 0
    while m in vals:
        m += 1
    return m


def compute_gh(S, limit):
    min_s = min(S)
    g = [0] * (limit + 1)
    h = [0] * (limit + 1)
    for x in range(limit + 1):
        g[x] = mex({g[x - s] for s in S if s <= x})
        if x < min_s:
            h[x] = 0  # terminal: no stone-removal move, pass unavailable
        else:
            h[x] = mex({g[x]} | {h[x - s] for s in S if s <= x})
    return g, h


def main():
    checked = 0
    for d in (1, 2, 3, 4):
        for n in range(1, 7):
            for a in range(1, 5):
                S = [a, (2 * n + 1) * a, (2 * n + 2 * d + 1) * a]
                lim = (2 * n + 2 * d + 20) * a
                g, h = compute_gh(S, lim)
                for x in range(lim + 1):
                    q = x // a
                    assert g[x] == q % 2
                    exp_h = 0 if q == 0 else (2 if q in (1, 2 * n + 1, 2 * n + 2 * d + 1) else 1 - (q % 2))
                    assert h[x] == exp_h
                    if x >= (2 * n + 2 * d + 2) * a:
                        np_mex = mex({h[x - s] for s in S if s <= x})
                        should_fail = (n == d and q == 4 * d + 2)
                        assert (h[x] != np_mex) == should_fail, (a, n, d, x, h[x], np_mex)
                checked += 1
    print(f"Unified scaled LMM 3(b)/(iii) theorem verified across {checked} (a,n,d) tuples: 0 errors.")

    # Diagnostic check for LMM Conjecture 3(a) family S = {1, 2n, 2n+1}
    print("Diagnostic on S = {1, 2n, 2n+1} (period & no-pass-mex mismatches for x >= 1):")
    for n in range(1, 7):
        S = [1, 2 * n, 2 * n + 1]
        lim = 20 * n + 40
        g, h = compute_gh(S, lim)
        mism = [x for x in range(1, lim + 1) if h[x] != mex({h[x - s] for s in S if s <= x})]
        per = 4 * n
        g_per = all(g[x] == g[x + per] for x in range(8 * n, lim - per))
        h_per = all(h[x] == h[x + per] for x in range(8 * n, lim - per))
        print(f"  n={n} S={S}: period_4n=({g_per},{h_per}), mismatches={mism}")


if __name__ == "__main__":
    main()
