"""Check the residual identity by playing both games on all small connected graphs."""
from collections import Counter
from functools import cache
from itertools import combinations

from check_cactus_apex_small import direct
from check_rank_three_small import canonical
from check_strict_third import components, fixed


def graphs(limit):
    # Delete a leaf of a spanning tree to obtain a connected predecessor.
    prior = [[]]
    for n in range(2, limit+1):
        current = {}
        for old in prior:
            for mask in range(1, 1 << (n-1)):
                edges = old + [(i, n-1) for i in range(n-1) if mask >> i & 1]
                current[canonical(n, edges)] = edges
        prior = list(current.values())
        for edges in prior:
            yield n, edges


def audit(n, edges, stats):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)

    @cache
    def matching(s):
        if not s:
            return 0
        i = min(s)
        return max([matching(s-{i})] + [1+matching(s-{i, j}) for j in s & adj[i]])

    @cache
    def invariants(s):
        independent = [set(t) for k in range(len(s)+1) for t in combinations(s, k)
                       if all(j not in adj[i] for i, j in combinations(t, 2))]
        alpha = max(map(len, independent))
        defect = max(len(p)-len(set().union(*(adj[i] & s for i in p)))
                     for p in independent)
        return alpha, matching(s), defect

    all_points = frozenset(range(n))
    alpha, nu, _ = invariants(all_points)
    tau = n-alpha
    stats['boards'] += 1
    for x in all_points:
        swap = list(range(n))
        swap[x], swap[0] = 0, x
        a, m, t = direct(n, [tuple(sorted((swap[i], swap[j]))) for i, j in edges])
        assert a == alpha
        d = m-tau
        parts = list(components(adj, all_points-{x}))
        stats['roots'] += 1
        if all(len(s) == 1 for s in parts):
            assert not t and d == 0 and 4413 <= 2410*n
            stats['stars'] += 1
            continue
        A = N = F = u = v = lower = 0
        for s in parts:
            b, h, k = invariants(s)
            hits = fixed(adj, s, adj[x] & s) if len(s) > 1 else [1]
            f = max(hits)
            assert min(hits) >= k >= b-h and 3*min(hits) >= b
            z = max(k, (b+2)//3)
            lower += 1205*(3*z-b) + 4*(h-b+z)
            if 3*f == b and h == b-f:
                assert k == f and all(y == f for y in hits)
                stats['tight components', len(s)] += 1
            A += b
            N += h
            F += f
            u += 3*f-b
            v += h-b+f
        q = nu-N
        h = t-1+A-F-d
        j = 1204*tau-1806*d-(2*nu-tau)-397
        assert alpha == t+A and q in (0, 1) and min(u, v, h, j) >= 0
        slack = 2410*n-7231*d-3204
        assert slack == 1209*(1-t)+4*q+1205*u+4*v+3619*h+2*j
        assert slack >= 1209*(1-t)+4*q+lower
        stats['deletion', int(t)] += 1


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    # The two adjacent centres of the equality example are 0 and 1.
    example = [{1, 2, 3}, {0, 4}, {0}, {0}, {1}]
    assert fixed(example, frozenset(range(5)), [1]) == [1]
    counts = Counter()
    for order, links in graphs(7):
        audit(order, links, counts)
    print(dict(counts))
