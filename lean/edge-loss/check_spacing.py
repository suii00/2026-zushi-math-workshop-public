"""Small-order checks of the local jumps and the rooted reduction in Spacing.md."""

from itertools import combinations


def bits(s):
    while s:
        t = s & -s
        yield t.bit_length() - 1
        s -= t


def connected(g, s):
    if not s:
        return False
    r = s & -s
    while True:
        u = s & neighbors(g, r)
        if not u & ~r:
            return r == s
        r |= u


def neighbors(g, s):
    r = 0
    for v in bits(s):
        r |= g[v]
    return r


def graphs(n):
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        g = [0] * n
        for j in bits(mask):
            v, w = edges[j]
            g[v] |= 1 << w
            g[w] |= 1 << v
        if connected(g, (1 << n) - 1):
            yield g


def extend(g, c):
    bit = 1 << len(g)
    return [a | (bit if c >> j & 1 else 0) for j, a in enumerate(g)] + [c]


def replay(g, i, extra, moves):
    p = i | extra
    for a, b, c in moves:
        assert len({a, b, c}) == 3
        assert g[a] >> b & 1 and g[b] >> c & 1
        assert p >> a & 1 and p >> b & 1 and not p >> c & 1
        p ^= (1 << a) | (1 << b) | (1 << c)
    assert not p & neighbors(g, p)
    return p.bit_count()


def local():
    totals = [0] * 3
    jumps = 0
    for n in range(2, 6):
        x, y = n, n+1
        for g in graphs(n):
            inds = [p for p in range(1 << n) if not p & neighbors(g, p)]
            for c in range(1, 1 << n):
                b = extend(g, c)
                pair = extend(b, 1 << x)
                for i in inds:
                    one, two = [], []
                    if i & c:
                        z = next(bits(i & c))
                        t = next(bits(g[z]))
                        one.append((x, z, t))
                        conflict = g[t] & i & ~(1 << z)
                        if conflict:
                            one.append((next(bits(conflict)), t, z))
                        two = one
                    else:
                        z = next(bits(c))
                        two.append((y, x, z))
                        if g[z] & i:
                            two.append((next(bits(g[z] & i)), z, x))
                    assert replay(b, i, 1 << x, one) >= i.bit_count() - 1
                    assert replay(pair, i, 3 << x, two) >= i.bit_count()
                    totals[0] += 1
                    totals[1] += 1
                    jumps += len(one)+len(two)
            for z in range(n):
                for v in bits(g[z]):
                    if g[v] != 1 << z:
                        continue
                    b = extend(g, 1 << z)
                    for i in inds:
                        moves = [(x, z, v)] if i >> z & 1 else []
                        assert replay(b, i, 1 << x, moves) >= i.bit_count()
                        totals[2] += 1
                        jumps += len(moves)
    print("single, pair, sibling", *totals, "jumps", jumps)


def reduce_head(g, d):
    # Direct search for certificates. No separator choice from the proof.
    allv = (1 << len(g)) - 1
    others = allv ^ (1 << d)
    leaves = sum(1 << v for v in bits(others) if g[v].bit_count() == 1)
    options = set()
    for y in bits(leaves):
        x = next(bits(g[y]))
        if g[x] & leaves & ~(1 << y):
            options.add(0)
        if x != d and connected(g, allv ^ (1 << x) ^ (1 << y)):
            options.add(1)
    for v, w in combinations(bits(others), 2):
        if g[v] >> w & 1 and all(connected(g, allv ^ (1 << z)) for z in (v, w)):
            options.add(2)
    # A two-point head with the leaf at the far end has to be extended first.
    assert options
    return min(options)


def root_counts():
    counts = [0]*3
    for n in range(3, 7):
        for g in graphs(n):
            for d in range(n):
                counts[reduce_head(g, d)] += 1
    print("sibling, pair, adjacent", *counts, "total", sum(counts))


if __name__ == "__main__":
    local()
    root_counts()
