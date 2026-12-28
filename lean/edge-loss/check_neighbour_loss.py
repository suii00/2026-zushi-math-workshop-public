"""Test the open-neighbourhood estimate on labelled and rooted boards."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations

from check_complement import prepare
from check_small_fans import tables, masks


def inspect(n, edges, counts, stats, seed):
    v = set(range(n))
    adj = [set() for _ in v]
    at, size, pair = tables(n)
    stable = (1 << (1 << n))-1
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
        stable &= ~pair[i, j]
    seen = {0}
    for _ in v:
        seen.update(set().union(*(adj[i] for i in seen)))
    if seen != v:
        return
    counts["graphs"] += 1
    full = (1 << n)-1
    independent = [frozenset(masks(s)) for s in masks(stable)]
    alpha = max(map(len, independent))
    moves = [(1 << i | 1 << j, 1 << k) for j in v for i, k in permutations(adj[j], 2)]

    @cache
    def best(s):
        return max((best(s ^ a ^ b) for a, b in moves if s & (a | b) == a),
                   default=s.bit_count())

    @cache
    def matching(u, marked):
        if not u:
            return 0
        i = min(u)
        return max([matching(u-{i}, marked)] +
                   [1+matching(u-{i, j}, marked) for j in u & adj[i]
                    if i in marked or j in marked])

    @cache
    def penalty(b):
        return max(len(x)+matching(b, x) for x in independent if x <= b)

    whole = frozenset(v)
    nu = matching(whole, whole)
    fixed = [best(full ^ (1 << h)) for h in v]
    assert min(fixed) >= alpha-nu
    loss = alpha-max(fixed)
    assert 13*loss+3 <= 5*n
    assert 9*loss <= 5*nu+15*(n-alpha-nu)+3 and 83*loss <= 30*n+6
    assert 2*loss <= alpha+5*(n-alpha-nu)
    tau = n-alpha
    assert 4*loss+(4 if tau > nu else 1) <= 3*tau
    assert 6*loss+(5 if tau > nu else 0) <= 5*tau-nu
    assert 29*loss+10 <= 10*n
    assert 6*loss <= 4*tau+((tau-nu-1)//2-1 if tau > nu else 0)
    assert 53*loss+6 <= 18*n
    assert 6*loss <= 4*tau+((2*nu-tau)//4-2 if tau > nu else 0)
    assert 16*loss <= 11*tau and 65*loss+10 <= 22*n
    assert 6*loss+(2 if tau > nu else 0) <= 4*tau and 3*loss+1 <= n
    ordinary = 2*nu-tau
    if tau > nu:
        extra = max(0, (ordinary-60+559)//560)
        assert 6*loss+2+extra <= 4*tau
        if ordinary > 34:
            assert 6*loss+2+(ordinary+192+559)//560 <= 4*tau
            assert 6*loss+2+(ordinary+74+300)//301 <= 4*tau
        if 3*alpha+extra >= 4*tau-4:
            assert 2*loss <= alpha
    assert 17*loss+7 <= 6*n
    if 17*loss+7 == 6*n:
        assert n == 4 and all(len(row) == 2 for row in adj)
        counts["weighted equality"] += 1
    for p in independent:
        b = frozenset().union(*(adj[i] for i in p))
        bound = len(p)-penalty(b)
        assert len(p)-len(b) <= bound <= min(fixed)
        counts["independent"] += 1
        counts["holes"] += n
        if n <= 5:
            for h in v:
                pegs, j, x = prepare(adj, p, h, stats, seed+h)
                assert x-j <= b
                keep = pegs-(j & b)
                assert all(not (adj[i] & keep) for i in keep)
                charge = matching(b, frozenset(j & b))
                score = len(pegs & p)-len(j & b)-charge
                assert score == len(p)-len(x & b)-charge
                assert bound <= score <= best(sum(1 << i for i in pegs)) <= fixed[h]
                counts["replays"] += 1

    # Compare the maximum deficiency against an independently optimized matching.
    for m in independent:
        if len(m) != alpha:
            continue
        cover = whole-m

        @cache
        def cross(y, z):
            if not y:
                return 0
            a = min(y)
            return max([cross(y-{a}, z)] +
                       [1+cross(y-{a}, z-{c}) for c in adj[a] & z])

        rank = cross(m, cover)
        diff = max(len(p)-len(set().union(*(adj[i] for i in p)))
                   for p in independent if p <= m)
        assert alpha-rank == diff <= min(fixed)
        counts["rank below matching"] += rank < nu
        counts["maximum"] += 1

    # All roots, with a direct distance computation using four external actions.
    inner = [(at[i] & at[j] & ~at[k], (1 << k)-(1 << i)-(1 << j))
             for j in v for i, k in permutations(adj[j], 2)]
    gap = n-alpha-nu
    for r in v:
        paid = inner+[(at[r], -(1 << r))]
        for j in adj[r]:
            paid.append((at[r] & at[j], -(1 << r)-(1 << j)))
            paid.append((at[r] & ~at[j], (1 << j)-(1 << r)))
        reached = 1 << full
        for depth in range(n+1):
            reached |= (reached & ~at[r]) << (1 << r)
            if reached & stable:
                d = depth+alpha-n
                assert d <= alpha-fixed[r] <= nu
                assert 3*d <= 2*alpha and 2*d <= alpha+5*gap and 13*d <= 5*n
                assert 9*d <= 5*nu+15*gap and 83*d <= 30*n
                assert 19*d <= 5*n+35*gap
                assert 6*d <= 5*tau-nu and 29*d <= 10*n
                assert 6*d <= 4*tau+gap//2 and 53*d <= 18*n
                assert 6*d <= 4*tau+(nu-gap)//4
                assert 16*d <= 11*tau and 65*d <= 22*n
                assert 6*d <= 4*tau and 3*d <= n
                forced = int(all(r in p for p in independent if len(p) == alpha))
                assert 6*560*d+ordinary+774 <= 4*560*tau
                assert 1806*d+ordinary+397 <= 1204*tau
                assert 7231*d+3204 <= 2410*n
                if ordinary <= 12:
                    assert 1806*d+ordinary+590 <= 1204*tau
                    assert 6*560*d+ordinary+1108 <= 4*560*tau
                assert (3*4482+1)*d+2241*(1+forced) <= 4482*n
                assert 3*d+2 <= 2*alpha and 3*d+2 <= n
                if d > 0:
                    assert 3*d+3 <= 2*alpha+forced
                    assert 3*d < 2*tau
                if 3*d+2 == n:
                    counts["two spare", n] += 1
                assert 4*d <= 3*tau and 17*d <= 6*n
                counts["roots"] += 1
                break
            prev = reached
            for src, step in paid:
                s = prev & src
                reached |= s << step if step > 0 else s >> -step
        else:
            raise AssertionError("no terminal")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    results, detail = Counter(), Counter()
    for order in range(2, 7):
        pairs = list(combinations(range(order), 2))
        for mask in range(1 << len(pairs)):
            inspect(order, [pairs[i] for i in masks(mask)], results, detail, mask)
    print(dict(results))
