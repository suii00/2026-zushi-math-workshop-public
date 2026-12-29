"""Direct checks for Stable.md without using a fractional matching oracle."""
from functools import cache
from itertools import combinations


def points(s):
    while s:
        v = s & -s
        yield v
        s -= v


def test(n, edges):
    allv = (1 << n) - 1
    g = {v: 0 for v in points(allv)}
    for a, b in edges:
        g[1 << a] |= 1 << b
        g[1 << b] |= 1 << a

    def connected(s):
        seen = s & -s
        for _ in range(s.bit_count()):
            old = seen
            for v in points(seen):
                seen |= g[v] & s
            if old == seen:
                break
        return bool(s) and seen == s

    @cache
    def matching(s):
        if not s:
            return 0
        v = s & -s
        return max([matching(s - v)] + [1 + matching(s - v - w) for w in points(g[v] & s)])

    def bipartite(left, right):
        mate = {}

        def extend(v, seen):
            for w in points(g[v] & right):
                if w in seen:
                    continue
                seen.add(w)
                if w not in mate or extend(mate[w], seen):
                    mate[w] = v
                    return True
            return False

        return sum(extend(v, set()) for v in points(left))

    def independent(s):
        return not any(s & g[v] for v in points(s))

    nu = matching(allv)
    twice = bipartite(allv, allv)
    r = twice - 2 * nu
    sets = [s for s in range(allv + 1) if independent(s)]
    alpha = max(map(int.bit_count, sets))
    largest = [s for s in sets if s.bit_count() == alpha]
    assert 0 <= r <= n - alpha - nu
    kernel = allv
    for j in sets:
        neighbors = 0
        for v in points(j):
            neighbors |= g[v]
        if j.bit_count() - neighbors.bit_count() == n - twice:
            kernel &= j
    core = allv ^ kernel
    for v in points(kernel):
        core &= ~g[v]
    assert bipartite(core, core) == core.bit_count()
    assert core.bit_count() - 2 * matching(core) == r
    bases = set()
    for size in range(r + 1):
        for ys in combinations(points(allv), size):
            y = sum(ys)
            h = allv ^ y
            stable = bipartite(h, h) == 2 * matching(h)
            predicted = not y & ~core and (core ^ y).bit_count() == 2 * matching(core ^ y)
            assert stable == predicted
            if stable:
                assert size == r
                bases.add(y)
    for j in sets:
        assert any(not y & j for y in bases)
    for y in bases:
        for z in bases:
            for p in points(y & ~z):
                assert any((y ^ p ^ q) in bases and (z ^ p ^ q) in bases
                           for q in points(z & ~y))
    deletions = set()
    eligible = set()
    for i in largest:
        assert bipartite(i, allv ^ i) == alpha - n + twice
        found = False
        for ys in combinations(points(allv ^ i), r):
            y = sum(ys)
            h = allv ^ y
            if matching(h) != nu:
                continue
            assert y in bases
            found = True
            assert independent(y) and bipartite(h, h) == 2 * nu
            assert all(g[v] & h for v in points(h) if g[v])
            eligible.add(y)
            if connected(h):
                deletions.add(y)
        assert found

    if not connected(allv):
        return 0, 0, 0, 0, 0, 0

    @cache
    def best(s):
        if independent(s):
            return s.bit_count()
        return max(best(s - a - b + c)
                   for a in points(s) for b in points(g[a] & s) for c in points(g[b] & ~s))

    bound = alpha + n - 2 * nu - 3 * (n - alpha - nu) - 1
    stronger = 0
    for x in points(allv):
        value = best(allv - x) + max(best(allv - x - v) for v in points(g[x]))
        if deletions:
            bonus = any(y & x for y in deletions)
            assert value >= bound + bonus
            stronger += bonus
    return 1, int(r == 0), int(bool(deletions)), stronger, len(eligible), len(deletions)


def main():
    for n in range(2, 7):
        edges = list(combinations(range(n), 2))
        rows = (test(n, (e for k, e in enumerate(edges) if mask >> k & 1))
                for mask in range(1 << len(edges)))
        print(n, 1 << len(edges), *map(sum, zip(*rows)))
    triangle = [(0, 1), (0, 2), (1, 2)]
    for j in range(3):
        v = 3 + 3 * j
        triangle.extend([(j, v), (v, v + 1), (v, v + 2)])
    counts = test(12, triangle)
    assert counts == (1, 0, 0, 0, 3, 0)
    print("triangle", *counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
