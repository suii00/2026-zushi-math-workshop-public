"""Direct tests of the seven-vertex reduction, independent of the word tables."""
from functools import cache
from itertools import combinations, permutations


def check(kind, flags):
    # Three K4s. All connections from the middle K4 pass through x.
    # The last two examples use an edge instead of the middle K4.
    small = kind in ("triangle", "path")
    c = 10 if small else 12
    n = c+1 if kind in ("triangle", "isolated") else c+3
    r, s, x, y, u, v = 0, 1, 4, 5, c-4, c-3
    edges = set()

    def add(i, j):
        assert 0 <= i < n and 0 <= j < n and i != j
        edges.add(tuple(sorted((i, j))))

    for block in (range(4), range(4, u), range(u, c)):
        edges.update(combinations(block, 2))
    add(c, r)
    add(c, x)
    add(y if kind == "path" else x, u)
    if kind == "path":
        add(c, c+1)
        add(c, c+2)
        add(y, c+1)
        add(x, c+2)
    elif small:
        add(c, y)
    else:
        for i, e in enumerate([(c, s), (x, v)]):
            if flags >> i & 1:
                add(*e)
        if kind != "isolated":
            add(c, c+1)
            add(c if kind == "cover" else c+1, c+2)

    adj = [0]*n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    all_points = (1 << n)-1

    @cache
    def invariants(mask):
        if not mask:
            return 0, 0
        bit = mask & -mask
        rest = mask-bit
        neighbours = adj[bit.bit_length()-1] & rest
        alpha, nu = invariants(rest)
        alpha = max(alpha, 1+invariants(rest-neighbours)[0])
        while neighbours:
            q = neighbours & -neighbours
            nu = max(nu, 1+invariants(rest-q)[1])
            neighbours -= q
        return alpha, nu

    def adjacent(i, j):
        return bool(adj[i] >> j & 1)

    alpha, nu = invariants(all_points)
    assert n-alpha-nu == 3
    required = alpha, n-6-alpha
    d = sum(1 << i for i in (r, s, x, y, u, v))
    assert invariants(all_points-d) == required
    assert all(adjacent(i, j) for i, j in
               [(s, r), (r, c), (c, x), (x, y), (y if kind == "path" else x, u), (u, v)])
    h = all_points-d
    if kind in ("triangle", "isolated"):
        assert not adj[c] & h
    elif kind in ("cover", "path"):
        assert 1+invariants((h ^ (1 << c)) & ~adj[c])[0] < alpha
    else:
        assert invariants(h ^ (1 << c))[0] < alpha
    if kind == "path":
        j = c+1
        assert adj[y] & h == (1 << j) and not adjacent(c, y)
        alt = h ^ (1 << c) ^ (1 << j) ^ (1 << x) ^ (1 << y)
        assert invariants(alt) == required
        assert 1+invariants((alt ^ (1 << y)) & ~adj[y])[0] == alpha
        order = (v, u, y, j, c, r, s)
        assert all(adjacent(i, k) for i, k in zip(order, order[1:]))
    elif small:
        assert adj[y] & h == (1 << c)
        # Take cx instead of xy, leaving y in the maximum independent set.
        assert invariants(h ^ (1 << c) ^ (1 << y)) == required

    # Examine every complementary KE graph. Count ordered witnesses
    # for the three earlier configurations without fixing the pairs.
    connected = hub = path = 0
    for six in combinations(range(n), 6):
        mask = sum(1 << i for i in six)
        if invariants(mask)[1] != 3 or invariants(all_points-mask) != required:
            continue
        reach = mask & -mask
        for _ in range(5):
            for i in six:
                if reach >> i & 1:
                    reach |= adj[i] & mask
        connected += (reach == mask)
        for a, b, p, q, j, k in permutations(six):
            if not (adjacent(a, b) and adjacent(p, q) and adjacent(j, k)):
                continue
            common = adj[b] & adj[p] & (all_points-mask)
            hub += (common & adj[j]).bit_count()
            if adjacent(q, j):
                path += common.bit_count()
    if kind == "path":
        assert path > 0
    elif small:
        assert connected > 0
    else:
        assert not (connected or hub or path), (kind, flags, connected, hub, path)

    jumps = [(1 << i | 1 << j, 1 << k)
             for i, j, k in permutations(range(n), 3)
             if adjacent(i, j) and adjacent(j, k)]

    @cache
    def best(mask):
        return max((best(mask ^ a ^ b) for a, b in jumps
                    if mask & (a | b) == a), default=mask.bit_count())

    result = max(best(all_points-(1 << i)) for i in range(n))
    assert 2*result >= alpha
    return n, alpha, nu, result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    for kind in ("isolated", "target", "cover"):
        rows = [check(kind, f) for f in range(4)]
        print(kind, len(rows), sorted(set(rows)))
    for kind in ("triangle", "path"):
        print(kind, check(kind, 0))
