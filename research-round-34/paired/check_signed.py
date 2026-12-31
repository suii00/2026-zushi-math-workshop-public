"""指定点の重みを引いた同時帰納の各主張を、通常跳躍だけで検査する。"""

from collections import Counter
from functools import cache
from itertools import combinations

from check_weighted import append_vertex, bits, boards


def engine(g):
    full = (1 << len(g))-1
    adj = {1 << i: row for i, row in enumerate(g)}

    @cache
    def independent(p):
        return all(not adj[x] & p for x in bits(p))

    @cache
    def alpha(p):
        if not p:
            return 0
        x = p & -p
        return max(alpha(p ^ x), 1+alpha(p & ~(x | adj[x])))

    @cache
    def ends(p):
        if independent(p):
            return frozenset([p])
        return frozenset().union(*(ends(p ^ a ^ b ^ c) for b in bits(p)
                                   for a in bits(adj[b] & p)
                                   for c in bits(adj[b] & ~p)))

    return full, adj, alpha, ends


def components(p, adj):
    while p:
        seen = todo = p & -p
        while todo:
            x = todo & -todo
            new = adj[x] & p & ~seen
            seen |= new
            todo = (todo ^ x) | new
        yield seen
        p ^= seen


def inspect(g):
    full, adj, alpha, ends = engine(g)
    size = int.bit_count
    pts = tuple(bits(full))
    leaf = sum(x for x in pts if size(adj[x]) == 1)
    eligible = sum(x for x in pts if all(size(c & adj[x]) == 1
                                         for c in components(full ^ x, adj)))
    pairs = list(combinations(pts, 2))
    returns = {}
    tally = Counter()
    for b in range(full+1):
        if b & ~eligible:
            continue
        good = full ^ b
        h = alpha(good)-size(b)

        def score(z, p=full):
            return max(size(t & good) for t in ends(p ^ z))

        f = {z: score(z) for z in range(1, full+1)}
        tally["boards"] += 1
        for z, value in f.items():
            assert 2*value >= h-max(1, size(z)-1), (g,b,z,value,h)
            tally["sets"] += 1
        low = sum(x for x in pts if 2*f[x] < h)
        assert alpha(good & ~low) == alpha(good)
        for x in bits(low):
            arm = adj[x] & leaf
            a = adj[x] & ~leaf
            assert size(a) == 1 and not arm & b and 1 <= size(arm) <= 2
            assert size(arm) + int(bool(x & b)) <= 2
            tally["low"] += 1
            if size(arm) == 1 and not x & b:
                v = full ^ arm ^ x
                value = max((size(t & good) for u in bits(adj[a] & v)
                             for t in ends(v ^ a ^ u) if not t & a), default=-1)
                assert 2*value >= h-1, (g,b,x,"contact")
                tally["contact"] += 1
        for x, y in pairs:
            assert min(f[x], f[y])+f[x | y] >= h
            if alpha(good & ~(x | y)) == alpha(good):
                assert 2*f[x | y] >= h, (g,b,x,y,"avoid")
                tally["avoid"] += 1
            if y & adj[x] or adj[x] & adj[y]:
                assert f[x]+f[y] >= h
            if y & adj[x] and leaf & good & (x | y):
                assert f[x]+f[y] >= h+1
        for x in pts:
            if any(f[x]+f[u] > h for u in bits(adj[x])):
                continue
            assert h % 2 == 0
            if x not in returns:
                ext, _, _, run = engine(append_vertex(g, x))
                returns[x] = [p for p in run(full) if not p & (x | (ext ^ full))]
            best = max((size(t & good) for t in returns[x]), default=-1)
            assert 2*best >= h, (g,b,x,"return")
            tally["return"] += 1
    return tally


if __name__ == "__main__":
    assert __debug__
    for n, graphs in boards(7):
        total = Counter()
        for g in graphs:
            total.update(inspect(g))
        cols = ("boards", "sets", "low", "contact", "avoid", "return")
        print(n, len(graphs), *(total[k] for k in cols))
