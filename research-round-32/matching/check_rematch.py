"""Check a lower bound for an arbitrary intermediate board in solitaire."""

from functools import cache
from itertools import combinations, permutations


def subsets(s):
    t = s
    while t:
        yield t
        t = (t - 1) & s
    yield 0


def bits(s):
    while s:
        yield s & -s
        s &= s - 1


def check(n, edges):
    full = (1 << n) - 1
    adj = {v: 0 for v in bits(full)}
    for u, v in edges:
        adj[u] |= v
        adj[v] |= u
    jumps = [(u | v, w) for v in adj for u, w in permutations(bits(adj[v]), 2)]

    @cache
    def end(p):
        return max((end(p ^ pair ^ hole) for pair, hole in jumps
                    if p & pair == pair and not p & hole), default=p.bit_count())

    @cache
    def match(a, b):
        if not a:
            return 0
        i = a & -a
        return max([match(a ^ i, b)] +
                   [1 + match(a ^ i, b ^ v) for v in bits(adj[i] & b)])

    def mates(a, b):
        if not a:
            yield ()
            return
        i = a & -a
        yield from mates(a ^ i, b)
        for v in bits(adj[i] & b):
            for other in mates(a ^ i, b ^ v):
                yield ((i, v),) + other

    total = increased = tight = longer = 0
    for target in subsets(full):
        if any(adj[i] & target for i in bits(target)):
            continue
        for pairs in mates(target, full ^ target):
            left = sum(i for i, _ in pairs)
            right = sum(v for _, v in pairs)
            outside = full ^ target ^ right
            unpaired = target ^ left
            for p in subsets(full):
                if any(p & i and p & v for i, v in pairs):
                    continue
                extra = outside & p
                if any(not adj[v] & target or adj[v] & unpaired for v in bits(extra)):
                    continue
                score = (p & target).bit_count() - extra.bit_count()
                gain = match(p & ~target, target & ~p) - (p & right).bit_count()
                assert 0 <= gain <= extra.bit_count()
                assert score + gain <= end(p)
                total += 1
                if gain:
                    increased += 1
                    tight += score + gain == end(p)
                    longer += not any(adj[u] & i and not p & (i | v)
                                      for u in bits(extra) for i, v in pairs)
    return total, increased, tight, longer


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled.")
    rows = []
    for n in range(1, 6):
        edges = list(combinations(bits((1 << n) - 1), 2))
        for m in range(len(edges) + 1):
            for graph in combinations(edges, m):
                rows.append(check(n, graph))
    print(len(rows), *(sum(column) for column in zip(*rows)))
