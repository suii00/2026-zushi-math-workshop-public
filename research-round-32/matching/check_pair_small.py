"""Directly check the paired bound on all connected KE graphs through six vertices."""

from functools import cache
from itertools import combinations


def verify_order(n):
    edges = list(combinations(range(n), 2))
    full = (1 << n) - 1
    vertices = [1 << i for i in range(n)]
    count = tight = arbitrary_fail = 0
    for bits in range(1 << len(edges)):
        nbr = {v: 0 for v in vertices}
        for k, (i, j) in enumerate(edges):
            if bits >> k & 1:
                nbr[1 << i] |= 1 << j
                nbr[1 << j] |= 1 << i
        reached = 1
        for _ in range(n-1):
            for v in vertices:
                if reached & v:
                    reached |= nbr[v]
        if reached != full:
            continue

        @cache
        def matching(p):
            if not p:
                return 0
            v = p & -p
            return max([matching(p ^ v)] +
                       [1 + matching(p ^ v ^ w) for w in vertices if w & p & nbr[v]])

        def independent(p):
            return all(not p & nbr[v] for v in vertices if p & v)

        nu = matching(full)
        sets = [p for p in range(1 << n) if independent(p)]
        alpha = max(map(int.bit_count, sets))
        if n - alpha != nu:
            continue
        count += 1
        maximum = [p for p in sets if p.bit_count() == alpha]

        @cache
        def best(p):
            if independent(p):
                return p.bit_count()
            return max(best(p ^ a ^ b ^ c)
                       for b in vertices if b & p
                       for a in vertices if a & nbr[b] & p
                       for c in vertices if c & nbr[b] & ~p)

        for x in vertices:
            d = best(full ^ x)
            options = [best(full ^ x ^ y) for y in vertices if y & nbr[x]]
            u = max(options)
            bound = alpha + n - 2*nu - 1
            assert d + u >= bound
            tight += d + u == bound
            arbitrary_fail += d + min(options) < bound
            if not all(x & p for p in maximum):
                assert min(n-d+1, n-u-1)*2 <= 3*nu
    print(n, count, n*count, tight, arbitrary_fail)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for order in range(2, 7):
        verify_order(order)
