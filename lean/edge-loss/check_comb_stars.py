"""CombStars.md. Direct moves on each tree and a separate count by groups."""
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from math import inf

from check_comb_delay import attach


def price(sizes):
    sizes = sorted(sizes)
    n = len(sizes)
    return min(sum(sizes[:b])+max(0, n-3*b)
               for b in range((n+3)//4, n+1))


@cache
def partition(sizes):
    # Pick a group containing the cheapest member. There is no
    # assumption about the numbers of groups, doubles or triples.
    if not sizes:
        return 0
    from itertools import combinations
    ans = inf
    for k in range(1, 5):
        for idx in combinations(range(1, len(sizes)), k-1):
            left = tuple(x for i, x in enumerate(sizes) if i and i not in idx)
            ans = min(ans, sizes[0]+(k == 4)+partition(left))
    return ans


def rules(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return [(a, b, c, 1 << a | 1 << b, 1 << c)
            for b in range(n) for a, c in permutations(adj[b], 2)]


def whole(arms):
    n, edges, roots, end = 1, [], [], []
    for teeth in arms:
        roots.append(n)
        edges.append((0, n))
        n = attach(edges, n, teeth)
        end.append(n-3-teeth[-1])  # c_j just before leaves, m_j, c_{j+1}
    sizes = tuple(map(len, arms))
    p = len(sizes)
    full = (1 << n)-1
    jumps = rules(n, edges)
    masks = [1 << i | 1 << j for i, j in edges]

    @cache
    def best(s):
        small = n
        for a, b, c, take, put in jumps:
            if (s & (take | put)) == take:
                small = min(small, 1+best(s ^ take ^ put))
        if small == n:
            assert not any(m & s == m for m in masks)
            return 0
        return small

    @cache
    def independent(s):
        if not s:
            return 0
        x = s & -s
        v = s ^ x
        for m in masks:
            if m & x:
                v &= ~m
        return max(independent(s ^ x), 1+independent(v))

    tau = n-independent(full)
    assert tau == 1+sum(sizes)+p
    loss = tuple(1+best(full ^ (1 << i))-tau for i in range(n))
    assert loss[0] == price(sizes), (arms, loss)
    assert min(loss) == price(sorted(sizes)[:-2]), (arms, loss)
    i = sizes.index(max(sizes))
    hole = roots[i]+1 if p in (1, 3) else end[i]
    assert loss[hole] == min(loss), (arms, hole, loss)
    z = best.cache_info().misses
    best.cache_clear()
    independent.cache_clear()
    return n, z, loss[0] - min(loss)


def combinations_audit():
    checks = 0
    for p in range(13):
        for v in combinations_with_replacement(range(1, 6), p):
            assert partition(v) == price(v)
            checks += 1
    print("groupings", checks)


def raw_audit():
    kinds = [v for k in range(1, 7) for v in product((1, 2), repeat=k)]
    for p in range(1, 5):
        totals = []

        def grow(prefix, idx, points):
            if len(prefix) == p:
                totals.append(whole(prefix))
                return
            for i in range(idx, len(kinds)):
                v = kinds[i]
                n = points+2+2*len(v)+sum(v)
                if n+5*(p-len(prefix)-1) <= 21:
                    grow(prefix+(v,), i, n)

        grow((), 0, 1)
        if totals:
            n, k, d = zip(*totals)
            print("boards", p, len(n), sum(n), sum(k), max(d))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    combinations_audit()
    raw_audit()
