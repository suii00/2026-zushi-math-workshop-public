"""Audit the branching restriction by direct play on rooted unlabelled trees."""
from functools import cache
from collections import Counter


@cache
def trees(n):
    def children(remaining, prev):
        if not remaining:
            yield ()
        for size in range(1, remaining + 1):
            for tree in trees(size):
                if tree >= prev:
                    for tail in children(remaining - size, tree):
                        yield (tree, *tail)
    return tuple(children(n - 1, ()))


def encode(tree):
    edges = []
    nodes = []
    def visit(subtree, parent):
        x = len(nodes)
        nodes.append(subtree)
        if parent is not None:
            edges.append((parent, x))
        for child in subtree:
            visit(child, x)
    visit(tree, None)
    return edges, nodes


@cache
def gain(tree):
    # The root is a vertex of M. Every jump contributes +1 or -1
    # according to which part contains the middle vertex.
    edges, nodes = encode(tree)
    n = len(nodes)
    adj = [set() for _ in nodes]
    delta = [-1] * n
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
        delta[y] = -delta[x]
    moves = [[] for _ in nodes]
    for y in range(n):
        for x in adj[y]:
            for z in adj[y] - {x}:
                moves[z].append(((1 << x) | (1 << y), delta[y]))

    @cache
    def play(holes):
        best = 0
        rest = holes
        while rest:
            z = rest & -rest
            rest -= z
            for both, value in moves[z.bit_length() - 1]:
                if not both & holes:
                    best = max(best, value + play((holes ^ z) | both))
        return best

    ans = play(1)
    play.cache_clear()
    return ans


def check(tree, counts):
    k = gain(tree)
    boundaries = [tree]
    forks = 0
    for t in boundaries:
        children = []
        for i, c in enumerate(t):
            for j, v in enumerate(c):
                assert gain(v) < gain(t)
                if 3*gain(v) > 2*k:
                    children.append((i, j))
                    boundaries.append(v)
        assert len(children) <= 2
        if len(children) == 2:
            forks += 1
            counts["same" if children[0][0] == children[1][0] else "different"] += 1
    assert forks <= 1 and len(boundaries) <= 2*k + 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    counts = Counter()
    for i in range(1, 14):
        for t in trees(i):
            check(t, counts)
            counts["trees"] += 1
        print(i, len(trees(i)), dict(counts))

    # The smallest exhaustive range does not contain a fork with both gains
    # above 2/3 of the root gain. Force both shapes with long paths.
    counts = Counter()
    branch = ()
    for i in range(1, 8):
        branch = ((branch,),)
        for t in (((branch, branch),), ((branch,), (branch,))):
            check(t, counts)
            assert gain(t) == i + 1
    assert counts == {"same": 5, "different": 5}
    print(dict(counts))
