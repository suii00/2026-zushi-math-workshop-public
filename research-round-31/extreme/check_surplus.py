"""Check the intermediate-position bound of PairedSurplus.md."""
from functools import lru_cache
from itertools import combinations, permutations


def graphs(n):
    edges = list(combinations(range(n), 2))
    for mask in range(2 ** len(edges)):
        adj = [0] * n
        for k, (v, w) in enumerate(edges):
            if mask >> k & 1:
                adj[v] |= 1 << w
                adj[w] |= 1 << v
        yield adj


def vertices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask -= low


def check(adj):
    n = len(adj)
    full = (1 << n) - 1
    jumps = [(1 << i | 1 << j, 1 << k)
             for j in range(n) for i, k in permutations(vertices(adj[j]), 2)]

    @lru_cache(None)
    def finish(pos):
        return max((finish((pos ^ gone) | dest) for gone, dest in jumps
                    if pos & gone == gone and not pos & dest),
                   default=pos.bit_count())

    def matching(rest, target, unm, extra, pairs):
        nonlocal count, sharp
        if not rest:
            if any(not adj[y] & target or adj[y] & unm for y in vertices(extra)):
                return
            for pos in range(full + 1):
                if any(pos & p == p for p in pairs):
                    continue
                score = (pos & target).bit_count() - (pos & extra).bit_count()
                assert finish(pos) >= score
                count += 1
                sharp += finish(pos) == score and bool(pos & extra)
            return
        y = rest & -rest
        matching(rest - y, target, unm, extra | y, pairs)
        for i in vertices(adj[y.bit_length() - 1] & unm):
            matching(rest - y, target, unm ^ (1 << i), extra, pairs + [y | 1 << i])
    count = sharp = 0
    for target in range(full + 1):
        if not any(adj[i] & target for i in vertices(target)):
            matching(full ^ target, target, target, 0, [])
    return count, sharp


if __name__ == "__main__":
    totals = [check(adj) for n in range(1, 6) for adj in graphs(n)]
    print(len(totals), *(sum(col) for col in zip(*totals)))
