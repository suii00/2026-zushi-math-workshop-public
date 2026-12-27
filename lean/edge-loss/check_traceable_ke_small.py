"""Direct checks for TraceableKE.md, without any branch tables."""

from functools import cache
from itertools import product

from check_simplicial_pairs_small import bits, clique, numbers, play


def patterns(m):
    yield "odd", 2*m-1, tuple(range(0, 2*m-1, 2)), (0, 1)
    yield "even", 2*m, tuple(range(1, 2*m, 2)), (0, 1, 2)
    for k in range(1, m):
        targets = tuple(range(0, 2*k, 2)) + tuple(range(2*k+1, 2*m, 2))
        yield "double", 2*m, targets, (2*k-2, 2*k-1, 2*k, 2*k+1)


@cache
def score(n, targets, holes, active):
    g = {1 << i: 0 for i in range(n)}
    for j in range(n-1):
        clique(g, (1 << j, 2 << j))
    for i, kind in zip(targets, active):
        if not kind:
            continue
        x = 1 << len(g)
        g[x] = g[2*x] = 0
        clique(g, (1 << i, x))
        clique(g, (x, 2*x))
        if kind == 2:
            clique(g, (1 << i, 2*x))
    target = sum(1 << j for j in targets)
    jumps = {(i+j, k) for j in g for i in bits(g[j]) for k in bits(g[j]-i)}

    @cache
    def match(outside, holes):
        if not outside or not holes:
            return 0
        p = outside & -outside
        ans = match(outside-p, holes)
        for u in bits(g[p] & holes):
            ans = max(ans, 1+match(outside-p, holes-u))
        return ans

    @cache
    def value(m):
        outside = m & ~target
        s = (m & target).bit_count() - 2*outside.bit_count()
        ans = s+2*match(outside, target & ~m)
        for p, q in jumps:
            if m & (p | q) == p:
                ans = max(ans, value(m-p+q))
        return ans

    full = sum(g)
    return max(value(full-(1 << j)) for j in holes)



def check(m):
    totals = {}
    for kind, n, targets, holes in patterns(m):
        count, low = totals.get(kind, (0, 100))
        for f in product(range(4), repeat=m):
            result = []
            for k in range(2):
                active = tuple(2 if x == 3 else (x >> k) & 1 for x in f)
                result.append(score(n, targets, holes, active))
            assert 2*max(result) >= m
            count += 1
            low = min(low, max(result))
        totals[kind] = count, low
    print("policies", m, totals)


def boards():
    for kind, n, targets, _ in patterns(4):
        g = {1 << i: 0 for i in range(n+6)}
        for i in range(n-1):
            clique(g, (1 << i, 2 << i))
        groups = [[1 << i] for i in targets]
        for k, a in enumerate(groups):
            if 2*k+1 < n:
                a.append(1 << (targets[k] ^ 1))
        for i, (a, b) in enumerate([(0, 1), (2, 2), (3, 3)]):
            x = 1 << (n+2*i)
            clique(g, (x, 2*x))
            groups[a].append(x)
            groups[b].append(2*x)
        for row in groups:
            clique(g, row)
        full = sum(g)
        alpha, nu = numbers(g, full)
        assert (alpha, nu) == (4, n//2+3)
        ans = play(g, full)
        assert 2*ans >= alpha
        print("board", kind, n, targets, alpha, nu, ans)


def chain():
    g = {1 << i: 0 for i in range(15)}
    for i in range(0, 15, 3):
        clique(g, [1 << j for j in range(i, i+3)])
        if i:
            clique(g, (1 << (i-1), 1 << i))
    full = sum(g)
    assert numbers(g, full) == (5, 7)
    count = hits = 0
    for s in range(1, full):
        if s.bit_count() != 9 or numbers(g, full-s)[1] != 3:
            continue
        if numbers(g, s)[0] != 5:
            continue
        count += 1
        front = s & -s
        seen = 0
        while front:
            u = front & -front
            seen |= u
            front = (front | (s & g[u])) & ~seen
        hits += seen == s
    assert count and not hits
    print("triangles", count, hits, play(g, full))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for m in range(2, 5):
        check(m)
    boards()
    chain()
