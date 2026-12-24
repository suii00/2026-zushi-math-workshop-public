"""Check the conditioning and summation in Relative.md (Python 3.12)."""

from fractions import Fraction
from itertools import combinations
from math import comb, exp, expm1, fsum, isclose, log2


def check_order(m):
    # Each bit in 'worlds' is a labelled graph. A candidate success
    # is the intersection of the masks forbidding its internal edges.
    points = range(m)
    edges = list(combinations(points, 2))
    num = 1 << len(edges)
    worlds = (1 << num) - 1
    absent = {e: worlds // ((1 << (1 << i)) + 1) for i, e in enumerate(edges)}
    events = {}
    for k in range(2, m+1):
        for group in combinations(points, k):
            mask = worlds
            for edge in combinations(group, 2):
                mask &= absent[edge]
            assert mask.bit_count() == num >> comb(k, 2)
            events[frozenset(group)] = mask

    checks = 0
    for c in range(m+1):
        A = set(range(c))
        for w in range(2, m):
            ordered = sorted((s for s in events if w <= len(s) <= w+1),
                             key=lambda s: (-len(s), len(s & A)))
            remaining = worlds
            for index, s in enumerate(ordered):
                delta = sum((events[t] & events[s]).bit_count() for t in ordered[:index]
                            if len(t & s) >= 2)
                denom = events[s].bit_count()
                q = Fraction((events[s] & remaining).bit_count(), remaining.bit_count())
                assert Fraction(denom - delta, num) <= q <= Fraction(denom, num)
                remaining &= ~events[s]
                checks += 1
    return checks


def mean(m, k):
    return comb(m, k) / (1 << comb(k, 2))


def mass(m, c, w, epsilon, gap):
    # gap = M + c - F_j. Compare the original expression with a
    # telescoping sum. Never form a small tail by subtracting two means.
    counts = [comb(c, a)*comb(m-c, w-a) for a in range(w+1)]
    assert sum(counts) == comb(m, w)
    unit = 1 << comb(w, 2)
    base = mean(m, w+1)
    total = fsum(exp(-base - sum(counts[:a])/unit)*(-expm1(-v/unit))
                 for a, v in enumerate(counts)
                 if (a > 0) == bool(epsilon) and gap < 3-epsilon+w+a)
    if not epsilon:
        short = exp(-base)*(-expm1(-counts[0]/unit)) if gap < 3+w else 0.
    else:
        b = max(1, gap-1-w)
        short = exp(-base - sum(counts[:b])/unit)*(-expm1(-sum(counts[b:])/unit))
    assert isclose(short, total, rel_tol=1e-11, abs_tol=1e-295)
    return short


def overlap(m, w):
    def pair(s, k):
        return sum(comb(s, i)*comb(m-s, k-i) / (1 << (comb(k, 2)-comb(i, 2)))
                   for i in range(2, min(s, k-1)+1))
    return max(pair(w+1, w+1), pair(w, w)+pair(w, w+1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("conditionals", sum(check_order(m) for m in range(3, 7)))
    trials = 0
    for m in (64, 127, 512, 2048):
        for c in (2, 3, m//7, m//2):
            for w in range(3, 31):
                for epsilon in (0, 1):
                    for gap in range(w, 2*w+5):
                        mass(m, c, w, epsilon, gap)
                        trials += 1
    print("telescoping", trials)
    for x in (24, 40, 64, 96):
        m = 2**x
        w = next(i for i in range(x, 3*x) if comb(m, i+1) <= (x**4 << comb(i+1, 2)))
        d = overlap(m, w)
        assert 0 < d < x**9 / m
        print(f"x={x} w={w} log2(overlap)={log2(d):.3f}")
