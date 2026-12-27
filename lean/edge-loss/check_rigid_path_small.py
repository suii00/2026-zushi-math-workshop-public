"""Direct path scores and graph examples for RigidPath.md."""

from functools import cache
from itertools import combinations, permutations

from check_simplicial_pairs_small import bits, clique, numbers, play


def chain(length, marked):
    g = {1 << j: 0 for j in range(2*(length+len(marked)))}
    for j in range(2*length-1):
        clique(g, (1 << j, 2 << j))
    for k, i in enumerate(marked):
        x = 1 << (2*(length+k))
        clique(g, (1 << i, x))
        clique(g, (x, 2*x))
    return g


def scores(length, side, marked):
    g = chain(length, marked)
    target = sum(1 << j for j in range(side, 2*length, 2))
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
    return max(value(full-(1 << j)) for j in range(3))


def paths(length):
    lows = []
    for side in (0, 1):
        anchors = list(range(side, 2*length, 2))
        low = min(scores(length, side, chosen)
                  for k in range(length+1) for chosen in combinations(anchors, k))
        lows.append(low)
    assert 2*max(lows) >= length
    return 2**(length+1), *lows


def graph(p, bridge):
    n = 12+3*bridge
    g = {1 << i: 0 for i in range(n)}
    for j in range(6):
        clique(g, (1 << j, 1 << ((j+1) % 6)))
    for k, j in enumerate(p):
        x = 1 << (6+2*k)
        for u in (x, 2*x):
            for v in (2*k, 2*j+1):
                clique(g, (u, 1 << v))
        clique(g, (x, 2*x))
    # A chord joining the two sites of a pair need not be present.
    # Connect pairs whose simultaneous use would increase alpha.
    for i, j in combinations(range(3), 2):
        k = 3-i-j
        if 2*p[k]+1 == (2*k+3) % 6:
            clique(g, tuple(1 << (6+2*u+v) for u in (i, j) for v in range(2)))
    if bridge:
        for i in (0, 12, 14):
            clique(g, (1 << 13, 1 << i))
    full = sum(g)
    alpha, nu = numbers(g, full)
    assert (alpha, nu) == (3+2*bridge, 6+bridge)
    ans = play(g, full)
    assert 2*ans >= alpha
    return ans


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for m in range(2, 6):
        print("path", m, *paths(m))
    for b in (0, 1):
        print("boards", b, *(graph(p, b) for p in permutations(range(3))))
