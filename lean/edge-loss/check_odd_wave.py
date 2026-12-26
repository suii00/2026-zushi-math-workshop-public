"""Finite counts at an odd entrance. The computations do not solve the game."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, exp, expm1, floor, fsum, log, log2


def graphs(m):
    edges = list(combinations(range(m), 2))
    for g in range(1 << len(edges)):
        adj = [0]*m
        sets = [0]
        for i, (x, y) in enumerate(edges):
            if g >> i & 1:
                adj[x] |= 1 << y
                adj[y] |= 1 << x
        for x, a in enumerate(adj):
            sets += [s | 1 << x for s in sets if not s & a]
        w = max(s.bit_count() for s in sets)
        top = [s for s in sets if s.bit_count() == w]
        yield adj, sets, w, top


def core(sets):
    common = sets[0]
    for s in sets:
        common &= s
    return common


def check(m):
    # Fix the first c vertices as contacts and restore their binomial weights
    # only for the ordered-pair test, which exchanges the two entrances.
    both = Counter()
    changed = switches = 0
    frequencies = Counter()
    many = Counter()
    for adj, sets, w, top in graphs(m):
        forced = core(top)
        for c in range(m+1):
            marked = (1 << c)-1
            a = min((s & marked).bit_count() for s in top)
            frequencies[c, w, a] += 1
            many[c, w, a] += int(len(top) > 1)
            if not a:
                continue
            minimizers = [s for s in top if (s & marked).bit_count() == a]
            minimal_core = core(minimizers)
            for q, row in enumerate(adj):
                if forced >> q & 1:
                    continue
                # Enumerate independent sets of R-q directly, retaining
                # the old entrance as the bit numbered m.
                keep = [s for s in sets if not s >> q & 1]
                keep += [s | 1 << m for s in keep if not s & marked]
                assert max(s.bit_count() for s in keep) == w
                new = [s for s in keep if s.bit_count() == w]
                assert not core(new) >> m & 1
                neighbors = row | ((marked >> q & 1) << m)
                r = neighbors.bit_count()
                a2 = min((s & neighbors).bit_count() for s in new)
                assert a2 >= 1
                both[c, a, r, a2, w] += comb(m, c)
                changed += int(a != a2)
                switches += (minimal_core >> q & 1)
    assert all(both[r, a2, c, a, w] == n for (c, a, r, a2, w), n in both.items())
    useful = 0
    for (c, w, i), n in frequencies.items():
        a0 = sum(v for (d, k, j), v in frequencies.items() if c == d
                 and (k < w or (k == w and j >= i)))
        den = 1 << comb(w, 2)
        mu = [Fraction(comb(c, j)*comb(m-c, w-j), den) for j in range(w+1)]
        eta = sum(Fraction(comb(w, t)*comb(m-w, w-t)*(1 << comb(t, 2)), den)
                  for t in range(2, w))
        bound = a0*mu[i]*(sum(mu[i:])+eta)
        assert many[c, w, i] <= bound
        useful += bound < n
    print("M", m, "pairs", sum(both.values()), "raw changed", changed,
          "extra candidates", switches, "groups", len(frequencies), "useful", useful)


def fib(j):
    a, b = 0, 1
    for _ in range(j):
        a, b = b, a+b
    return a


def log_sum(j, m, w, depth):
    # Log of S_w/binom(M,d), dropping only c < d-depth in this experiment.
    d = fib(j)-m
    high = d+1+2*w
    assert 2 <= d-depth and 100*high <= 52*m and w <= 10*log2(m+j+3)
    unit = 1 << comb(w, 2)
    lam = comb(m, w)
    lam_next = comb(m, w+1)/(1 << comb(w+1, 2))
    weight = {d: 0.0}
    for c in range(d+1, high+1):
        weight[c] = weight[c-1]+log((m-c+1)/c)
    for c in range(d-1, d-depth-1, -1):
        weight[c] = weight[c+1]+log((c+1)/(m-c))
    logs = []
    for c in range(d-depth, high+1):
        first = max(1, c-d-1-w)
        low = sum(comb(c, i)*comb(m-c, w-i) for i in range(first))
        tail = (lam-low)/unit
        logs.append(weight[c]-low/unit+log(-expm1(-tail)))
    a = max(logs)
    return a+log(fsum(exp(b-a) for b in logs))-lam_next


def ratio(j, m, k, depth=80):
    return log_sum(j, m, k+1, depth)-log_sum(j, m, k, depth)


def crossing(j, low, high, k):
    assert ratio(j, low, k) < 0 < ratio(j, high, k)
    while low+1 < high:
        mid = (low+high)//2
        if ratio(j, mid, k) < 0:
            low = mid
        else:
            high = mid
    for m in (low, high):
        x = log2(m+j+3)
        assert floor(2*x-2*log2(x)+2*log2(exp(1))-1) == k
        assert abs(ratio(j, m, k, 160)-ratio(j, m, k, 80)) < 1e-10
    print("j", j, "M", high, "k", k, "log ratios",
          format(ratio(j, low, k), ".7g"), format(ratio(j, high, k), ".7g"))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    for size in (3, 4, 5, 6):
        check(size)
    for j, upper, k in ((31, 134, 33), (39, 142, 43), (47, 132, 54)):
        scale = 100*fib(j)
        crossing(j, scale//upper, scale//(upper-2), k)
