"""Test MarkedPath.md without any branch tables."""
from functools import cache
from itertools import combinations, permutations


def test(t, extra, chords):
    # Consecutive blocks use the first two sites for the path.
    p = 4*t
    n = p+1+extra
    adj = [0]*n

    def link(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    link(0, p)
    if extra:
        link(p, p+1)
    for k in range(t):
        for i, j in combinations(range(4*k, 4*k+4), 2):
            link(i, j)
        if k:
            link(4*k-3, 4*k)
            if chords:
                link(4*k-4, 4*k)

    @cache
    def invariants(m):
        if not m:
            return 0, 0
        bit = m & -m
        left = m-bit
        nb = left & adj[bit.bit_length()-1]
        alpha, nu = invariants(left)
        alpha = max(alpha, 1+invariants(left-nb)[0])
        while nb:
            j = nb & -nb
            nu = max(nu, 1+invariants(left-j)[1])
            nb -= j
        return alpha, nu

    full = (1 << n)-1
    path = [4*k+i for k in range(t) for i in (0, 1)]
    h = full-sum(1 << j for j in path)
    target = [p]+[4*k+2 for k in range(t)]
    alpha, nu = invariants(full)
    assert n-alpha-nu == t
    assert invariants(h) == (alpha, h.bit_count()-alpha)
    assert invariants(sum(1 << j for j in target))[0] == alpha
    assert all(adj[i] >> j & 1 for i, j in zip([0]+path[1::2], target, strict=True))

    steps = [(1 << i | 1 << j, 1 << k) for j in range(n)
             for i, k in permutations(range(n), 2) if adj[j] >> i & 1 and adj[j] >> k & 1]

    @cache
    def best(m):
        return max((best((m ^ b) | c) for b, c in steps if m & (b | c) == b),
                   default=m.bit_count())

    f = max(best(full-(1 << j)) for j in range(n))
    assert 2*f >= alpha
    return n, alpha, nu, f


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    for pairs in range(2, 5):
        for tail in (0, 1):
            print(pairs, tail, [test(pairs, tail, b) for b in (False, True)])
