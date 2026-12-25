"""Labelled representatives of positions with disjoint assigned pairs."""
from functools import cache
from itertools import combinations, permutations

from check_components import connected


def test(adj, x, k, r):
    p = (1 << k) - 1
    jumps = [(1 << u | 1 << v, 1 << w)
             for v, row in enumerate(adj) for u, w in permutations(row, 2)]

    @cache
    def best(q):
        return max((best(q ^ a ^ b) for a, b in jumps if q & a == a and not q & b),
                   default=q.bit_count())

    f = best(p)
    best.cache_clear()
    delta = 3*f - (k-x+r)
    assert delta >= 0
    return delta


def visit(n, r, x, k, t):
    # X = [0,x), Y = [x,k), H = [k,k+r), others vacant.
    # The first r X-pegs match the H-holes in order.
    # The first 2t of them are paired, in consecutive twos.
    v = set(range(n))
    required = {(i, k+i) for i in range(r)} | {(i, i+1) for i in range(0, 2*t, 2)}
    options = [(a, b) for a, b in combinations(range(n), 2)
               if (b >= k+r or a < x <= b) and (a, b) not in required]
    adj = [set() for _ in v]
    for a, b in required:
        adj[a].add(b)
        adj[b].add(a)
    total = tight = many = 0
    for mask in range(1 << len(options)):
        if mask:
            a, b = options[(mask & -mask).bit_length()-1]
            adj[a] ^= {b}
            adj[b] ^= {a}
        if connected(adj, v):
            delta = test(adj, x, k, r)
            total += 1
            tight += (delta == 0)
            many += (t >= 2)
    return total, tight, many


def check(n, many_only=False):
    counts = [0, 0, 0]
    for t in range(2 if many_only else 1, n//4+1):
        for r in range(2*t, n//2+1):
            for k in range(r, n-r+1):
                for x in range(r, k+1):
                    counts = [i+j for i, j in zip(counts, visit(n, r, x, k, t))]
    print(n, *counts, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    for size in range(4, 8):
        check(size)
    check(8, many_only=True)
