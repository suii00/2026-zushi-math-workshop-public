"""Finite checks of the central summands and the change of entrance."""

from itertools import combinations
from math import comb, expm1, floor, log, log2, sqrt


def fibonacci(p):
    a, b = 0, 1
    for _ in range(p):
        a, b = b, a + b
    return a


def entropy(u):
    return -u * log2(u) - (1 - u) * log2(1 - u)


def central_terms():
    # Approximate the entropy threshold by a fixed rational in the input.
    num, den = 11002786443836, 10**14
    count = 0
    ratios = []
    for p in (45, 75, 89, 125, 163):
        f = fibonacci(p)
        m = f * den // (den + num)
        d = f - m
        n = m + p + 3
        x = log2(n)
        w = round(2 * x - 2 * log2(x) + 2 / log(2) - 1)
        u = d / m
        scale = (1 - u) / u
        assert 0 < u < 0.5
        lam = {k: comb(m, k) / (1 << comb(k, 2)) for k in range(w, w + 3)}
        assert x / 4 < lam[w] < 100 * x
        for k in (w, w + 1):
            i = k // 2
            c = d + 1 + k + i
            denom = 1 << comb(k, 2)
            # Exact counts at the threshold and below it, before division.
            below = sum(comb(c, j) * comb(m - c, k - j) for j in range(i))
            at = comb(c, i) * comb(m - c, k - i)
            # Binomial ratios avoid constructing a coefficient of order 2^m.
            base = d + 1 + w
            log_binom_ratio = sum(log((m - a) / (a + 1)) for a in range(base, c))
            log_lhs = (log_binom_ratio - u * w * log(scale)
                       + lam[w + 1] - lam[k + 1] - below / denom
                       + log(-expm1(-at / denom)))
            log_rhs = w * (1 - entropy(u)) * log(2) - log(x) / 2 + log(lam[k])
            if k == w:
                log_rhs -= lam[w]
            assert log_lhs - log_rhs > log(1 / 4)
            ratios.append(log_lhs - log_rhs)
            count += 1
    print("central terms", count, "minimum log ratio", f"{min(ratios):.4f}")


def independent_sets(m, graph):
    edges = [1 << a | 1 << b for i, (a, b) in enumerate(combinations(range(m), 2))
             if graph >> i & 1]
    return [s for s in range(1 << m) if all(s & e != e for e in edges)]


def transfer(m):
    # Fix q as vertex zero. Subsets are represented by bit masks.
    checked = [0, 0]
    for graph in range(1 << comb(m, 2)):
        sets = independent_sets(m, graph)
        without_q = [s for s in sets if not s & 1]
        k = max(s.bit_count() for s in sets)
        maxima = {s for s in without_q if s.bit_count() == k}
        if not maxima:
            continue
        near = (graph & ((1 << (m - 1)) - 1)) << 1
        for c in range(1 << m):
            if any(s.bit_count() == k - 1 and not s & c for s in without_q):
                continue
            assert all(s & c for s in sets if s.bit_count() == k)
            # R-q has the old sets without q and those using the new vertex.
            new = without_q + [s | 1 << m for s in without_q if not s & c]
            size = max(s.bit_count() for s in new)
            result = {s for s in new if s.bit_count() == size}
            assert result == maxima
            new_near = near | ((c & 1) << m)
            assert min((s & new_near).bit_count() for s in result) == min(
                (s & near).bit_count() for s in maxima)
            checked[c & 1] += 1
    print("transfer", m, "q outside / inside", *checked)


if __name__ == "__main__":
    central_terms()
    transfer(5)
