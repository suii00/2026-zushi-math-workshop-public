"""Check the two scores using every internal move, then the terminal matching."""
from functools import cache
from check_branch_gain import trees, encode


@cache
def scores(tree):
    edges, nodes = encode(tree)
    n = len(nodes)
    edges.append((0, n))  # auxiliary parent in C, available only for Q
    adj = [set() for _ in range(n + 1)]
    part = [-1] * (n + 1)
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
        part[y] = -part[x]
    m = sum(1 << x for x in range(n + 1) if part[x] == -1)
    moves = [[] for _ in adj]
    for y in range(n + 1):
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
    def play(holes, universe):
        best = pairs(holes & m, universe & ~(m | holes))
        rest = holes
        while rest:
            z = rest & -rest
            rest -= z
            for both, value in moves[z.bit_length()-1]:
                if both & universe == both and not both & holes:
                    best = max(best, value + play((holes ^ z) | both, universe))
        return best

    ans = play(1, (1 << n)-1), play(1, (1 << (n+1))-1)
    play.cache_clear()
    pairs.cache_clear()
    return ans


def check(tree):
    P, Q = scores(tree)
    kids = [u for x in tree for u in x if u]
    pq = [scores(u) for u in kids]
    assert Q >= P >= int(bool(tree))
    assert 2*P >= sum(a for a, b in pq)
    if len(kids) >= 2:
        assert P >= max(b for a, b in pq)
        assert Q >= 1 + sum(sorted(a for a, b in pq)[-2:])
    if len(kids) == 1:
        assert P > pq[0][0] and Q >= pq[0][1]
    assert P*P*Q >= P + sum(a*a*b for a, b in pq)
    # All but at most one child in C have a child in M in a matched tree.
    if tree.count(()) <= 1:
        assert len(tree) <= 2*P
    return len(kids) >= 2, P < Q


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    total = forks = strict = 0
    for n in range(1, 13):
        for tree in trees(n):
            fork, gain = check(tree)
            total += 1
            forks += fork
            strict += gain
    print("trees", total, "branching", forks, "extra parent helps", strict)
