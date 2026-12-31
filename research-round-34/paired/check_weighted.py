"""問題13の部分得点について、連結盤の全ての占有配置から得点を計算する。"""

from collections import Counter, defaultdict
from functools import cache
from itertools import chain, combinations, permutations, product


def bits(m):
    while m:
        v = m & -m
        yield v
        m ^= v


def append_vertex(g, adj):
    new = 1 << len(g)
    return tuple(row | (new if adj >> i & 1 else 0) for i, row in enumerate(g)) + (adj,)


def canonical(g):
    """隣点の次数列で先に分け、その後全ての区別できない置換を試す。"""
    groups = defaultdict(list)
    for i, row in enumerate(g):
        contacts = sorted(g[x.bit_length()-1].bit_count() for x in bits(row))
        groups[tuple(contacts)].append(i)

    def ordered(order):
        return tuple(sum(1 << j for j, v in enumerate(order) if g[u] & (1 << v))
                     for u in order)

    blocks = [permutations(groups[key]) for key in sorted(groups)]
    return min(ordered(tuple(chain.from_iterable(seq))) for seq in product(*blocks))


def boards(upper):
    graphs = {(0,)}
    for n in range(2, upper+1):
        graphs = {canonical(append_vertex(g, row)) for g in graphs
                  for row in range(1, 1 << (n-1))}
        yield n, sorted(graphs)


def analyze(g):
    n = len(g)
    full = (1 << n)-1
    adj = {1 << i: row for i, row in enumerate(g)}
    size = int.bit_count
    items = tuple(bits(full))
    states = sorted(range(full), key=size)
    independent = [v for v in states if all(not (adj[x] & v) for x in bits(v))]
    alpha = size(independent[-1])
    mandatory = full
    for v in independent:
        if size(v) == alpha:
            mandatory &= v

    @cache
    def final(p):
        if all(not (adj[x] & p) for x in bits(p)):
            return frozenset([p])
        return frozenset().union(*(final(p ^ a ^ b ^ c) for b in bits(p)
                                   for a in bits(p & adj[b]) for c in bits(adj[b] & ~p)))

    holes = [v for v in range(1, full+1) if size(v) <= 3]
    terminals = {v: final(full ^ v) for v in holes}
    assert all(ends and ends <= set(independent) for ends in terminals.values())
    total = Counter()
    bad = {}
    for B in range(full+1):
        if size(B) >= alpha:
            continue
        h = alpha-size(B)
        f = {v: max(size(z & ~B) for z in ends) for v, ends in terminals.items()}

        def check(name, v, val):
            total[name] += 1
            if val < h:
                total["bad"+name] += 1
                bad.setdefault(name, (g, B, alpha, v, val))

        low = [x for x in items if 2*f[x] < h]
        for x in low:
            leaves = [a for a in bits(adj[x]) if size(adj[a]) == 1]
            others = [a for a in bits(adj[x]) if size(adj[a]) >= 2]
            if not B & x:
                check("support", x, h if 1 <= len(leaves) <= 2 and len(others) == 1 else 0)
                check("must", x, h if not mandatory & x else 0)
        for x, y in combinations(low, 2):
            check("distance", (x,y), h if not (adj[x] & adj[y]) else 0)
        for x in items:
            check("single", x, 2*f[x]+1)
            if size(adj[x]) == 1:
                check("leaf", x, 2*f[x]+int(bool(mandatory & x)))
        for x, y in combinations(items, 2):
            v = x | y
            check("two", v, 2*f[v]+1)
            check("pair", v, f[v]+min(f[x], f[y]))
            if y & adj[x]:
                check("edge", v, f[x]+f[y])
            for z in bits(full ^ v):
                check("triple", (v, z), f[v]+f[v|z]+1)
    return total, bad


def main():
    assert __debug__
    for n, graphs in boards(7):
        assert len(graphs) == (1, 2, 6, 21, 112, 853)[n-2]
        total = Counter()
        for g in graphs:
            stats, bad = analyze(g)
            total.update(stats)
            assert not bad, bad
        keys = ("single", "two", "edge", "triple", "support", "distance")
        print(n, len(graphs), *(total[k] for k in keys))


if __name__ == "__main__":
    main()
