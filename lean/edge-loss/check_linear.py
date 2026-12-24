"""Audit the two starts, requiring the donor root to finish vacant and unmatched."""
from functools import cache
from check_branch_gain import trees, encode


@cache
def scores(tree):
    edges, nodes = encode(tree)
    n = len(nodes)
    adj = [set() for _ in range(n)]
    part = [-1] * n
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
        part[y] = -part[x]
    m = sum(1 << x for x in range(n) if part[x] == -1)
    moves = [[] for _ in adj]
    for y in range(n):
        for x in adj[y]:
            for z in adj[y] - {x}:
                moves[z].append(((1 << x) | (1 << y), part[y]))

    @cache
    def pairs(holes, live):
        if not holes:
            return 0
        v = holes & -holes
        rest = holes - v
        ans = pairs(rest, live)
        for x in adj[v.bit_length()-1]:
            if (1 << x) & live:
                ans = max(ans, 1 + pairs(rest, live ^ (1 << x)))
        return ans

    @cache
    def play(holes, donor):
        universe = (1 << n) - 1
        if donor:
            best = pairs((holes & m) - 1, universe & ~(m | holes)) if holes & 1 else -2*n-1
        else:
            best = pairs(holes & m, universe & ~(m | holes))
        rest = holes
        while rest:
            z = rest & -rest
            rest -= z
            for both, value in moves[z.bit_length()-1]:
                if both & universe == both and not both & holes:
                    best = max(best, value + play((holes ^ z) | both, donor))
        return best

    ordinary = play(1, False)
    reserved = max(play(1 | (1 << y), True) for y in adj[0])
    ans = ordinary, min(ordinary, reserved)
    play.cache_clear()
    pairs.cache_clear()
    return ans


def check(tree, counts):
    p, r = scores(tree)
    kids = [u for x in tree for u in x if u]
    subs = sum(sum(scores(u)) for u in kids)
    assert 0 <= r <= p
    if tree.count(()) <= 1:
        assert len(tree) <= 2*(p+r-subs)
        counts["tested"] += 1
        counts["equal"] += len(tree) == 2*(p+r-subs)
        counts["rounded_equal"] += (len(tree)+1)//2 == p+r-subs
    counts["trees"] += 1
    counts["positive"] += r > 0


if __name__ == "__main__":
    from collections import Counter
    if not __debug__:
        raise RuntimeError("Run without -O")
    counts = Counter()
    for n in range(2, 13):
        for tree in trees(n):
            check(tree, counts)
    print(dict(counts))
