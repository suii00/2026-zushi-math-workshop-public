"""Check the coefficient shift, graph surgery and a phase integral."""
from itertools import combinations
from math import comb, log, log2, sqrt


def independent_sets(m, edges):
    for w in range(m, 0, -1):
        sets = [set(s) for s in combinations(range(m), w)
                if all(e not in edges for e in combinations(s, 2))]
        if sets:
            return sets


def graph_test():
    m = 5
    pairs = list(combinations(range(m), 2))
    trials = 0
    for g in range(1 << len(pairs)):
        edges = {e for i, e in enumerate(pairs) if g >> i & 1}
        choices = independent_sets(m, edges)
        for c in range(2, m-1):
            for selected in combinations(range(m), c):
                C = set(selected)
                I = min(choices, key=lambda s: len(s & C))
                a = len(I & C)
                for z in set(range(m)) - C - I:
                    for D in [C] + [C | {y} for y in set(range(m)) - C - I - {z}]:
                        # Determine w and a anew, directly on the induced graph.
                        left = sorted(set(range(m)) - {z})
                        new = {(i, j) for i, j in combinations(range(m-1), 2)
                               if (left[i], left[j]) in edges}
                        cohorts = independent_sets(m-1, new)
                        aa = min(len({left[i] for i in J} & D) for J in cohorts)
                        assert (len(cohorts[0]), aa) == (len(I), a)
                        assert m-1+len(D) <= m+c
                        trials += 1
    return trials


def coefficients():
    tests = 0
    for m in range(5, 45):
        for c in range(2, m-1):
            assert comb(m-1, c+1) * m * (c+1) == comb(m, c)*(m-c)*(m-c-1)
            for w in range(1, min(m, 12)):
                for a in range(w+1):
                    old = comb(c, a)*comb(m-c, w-a)
                    new = comb(c+1, a)*comb(m-c-2, w-a)
                    if old:
                        left = new*(c+1-a)*(m-c)*(m-c-1)
                        right = old*(c+1)*(m-c-w+a)*(m-c-1-w+a)
                        assert left == right
                        tests += 1
    return tests


def phase_test():
    phi = (1+sqrt(5))/2
    lam, gamma = log(sqrt(5), phi), log(2, phi)
    n = 100000
    for d in (3, 9):
        def phase(t):
            u = phi**t
            q = min(0.5, u-1)
            return 2**(d+1+lam+t)*(1-q)**2/q

        minimum = 2**(d+lam)*1.5**gamma
        assert abs(phase(log(1.5, phi))/minimum-1) < 1e-12
        assert min(phase(k/n) for k in range(1, n+1)) >= minimum-1e-10
        # On [F_j,F_(j+1)], n/F_(j+1) tends to a uniform coordinate.
        mean = sum(log2(phase(-log(1-(1-1/phi)*(k+0.5)/n, phi)))
                   for k in range(n))/n
        limit = d+1+lam+1/log(phi)
        assert abs(mean-limit) < 1e-5
        print(d, round(minimum, 5), round(mean, 5), round(limit, 5))


if __name__ == "__main__":
    print("core changes", graph_test())
    print("ratios", coefficients())
    phase_test()
