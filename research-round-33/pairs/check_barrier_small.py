"""Check the two-hole score directly, without using the joining tables."""
from functools import cache
from itertools import combinations


def bits(a):
    while a:
        yield a & -a
        a &= a - 1


def check(n, edges):
    allv = (1 << n) - 1
    adj = {x: 0 for x in bits(allv)}
    for v, w in edges:
        x, y = 1 << v, 1 << w
        assert x != y and not adj[x] & y
        adj[x] |= y
        adj[y] |= x
    seen = 1
    while any(adj[x] & ~seen for x in bits(seen)):
        for x in bits(seen):
            seen |= adj[x]
    if seen != allv:
        return None

    sets = [(0, 0)]
    for v in adj:
        sets.extend([(a | v, b | adj[v]) for a, b in sets if not b & v])
    delta = max(a.bit_count() - b.bit_count() for a, b in sets)
    kernel = allv
    for a, b in sets:
        if a.bit_count() - b.bit_count() == delta:
            kernel &= a
    border = 0
    for v in bits(kernel):
        border |= adj[v]
    s = border.bit_count()

    @cache
    def nu(p):
        if not p:
            return 0
        x = p & -p
        return max([nu(p ^ x)] + [1 + nu(p ^ x ^ y) for y in bits(p & adj[x])])

    @cache
    def best(p):
        candidates = [best(p ^ x ^ y ^ z) for y in bits(p)
                      for x in bits(adj[y] & p) for z in bits(adj[y] & ~p)]
        if not candidates:
            assert not any(adj[x] & p for x in bits(p))
            return p.bit_count()
        return max(candidates)

    u = n - 2*nu(allv)
    assert u - delta == (allv ^ kernel ^ border).bit_count() - 2*nu(allv ^ kernel ^ border)
    low = 2*u + s - s//4 - 1
    diffs = []
    for x in adj:
        score = best(allv ^ x) + max(best(allv ^ x ^ y) for y in bits(adj[x]))
        assert score >= low
        diffs.append(score - low)
    return s, u, u - delta, min(diffs), diffs.count(0)


def main():
    for n in range(2, 7):
        edges = list(combinations(range(n), 2))
        count = tight = positive = 0
        for mask in range(1 << len(edges)):
            result = check(n, (e for i, e in enumerate(edges) if (mask >> i) & 1))
            if result is not None:
                count += 1
                positive += result[0] > 0
                tight += result[-1]
        print(n, count, positive, tight)

    # A pendant edge and three triangles, joined to two or four 2-leaf stars.
    edges = [(0, 1)]
    for v in (2, 5, 8):
        edges.extend([(0, v), (v, v+1), (v+1, v+2), (v+2, v)])
    for v, p in enumerate((3, 6, 9, 1)):
        i = 11 + 3*v
        edges.extend([(p, i), (i, i+1), (i, i+2)])
        if v in (1, 3):
            result = check(i+3, edges)
            assert result[:3] == (v+1, v+4, 3)
            print(i+3, *result)


if __name__ == "__main__":
    main()
