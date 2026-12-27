"""Independent 0-1 BFS on the entire joined graphs for BranchRelay.md."""
from collections import Counter
from itertools import combinations

from check_branch_replace import Board, trees
from check_slope import metrics, solve


EDGE = {5: [(0, -4), (-3, -6), (-8, -9), (-13, -20)],
        31: [(-5, -25), (-23, -39), (-50, -56), (-81, -124)]}
SHARE = {5: [None, (-6, -8), (-9, -13), (-23, -18)],
         31: [None, (-42, -54), (-56, -81), (-142, -112)]}


def inspect(adj):
    vertices = frozenset(range(len(adj)))
    graph = tuple(map(frozenset, adj))
    alpha, moves, end, path = solve(graph, vertices, 0)
    masks = [set(s) for s in combinations(vertices, alpha)]
    forced = set.intersection(*(s for s in masks if all(not adj[i] & s for i in s)))
    return alpha, moves + alpha - len(adj), forced, end, path[0][0]


def join(adj, z, tree, shared):
    n = len(adj)
    result = [set(r) for r in adj] + [set() for _ in range(tree.n-shared)]
    ids = ([z] if shared else []) + list(range(n, len(result)))
    if not shared:
        result[z].add(n)
        result[n].add(z)
    for u, row in enumerate(tree.adj):
        result[ids[u]].update(ids[v] for v in row)
    return result


def check(n, branches):
    counts = Counter()
    possible = list(combinations(range(n), 2))
    for mask in range(1 << len(possible)):
        adj = [set() for _ in range(n)]
        for i, (u, v) in enumerate(possible):
            if mask >> i & 1:
                adj[u].add(v)
                adj[v].add(u)
        distance = metrics(adj, set(range(n)), 0)
        if len(distance) < n:
            continue
        alpha, d, forced, end, first = inspect(adj)
        counts['graphs'] += 1
        for z, r in distance.items():
            for branch in branches:
                for shared in range(1 + int(z != 0)):
                    g = join(adj, z, branch, shared)
                    ag, dg, *_ = inspect(g)
                    t = branch.t
                    penalty = (max(int(z in forced), t) if shared else int(z in forced)*t)
                    assert ag == alpha + branch.alpha - penalty
                    for size, peg in [(1, 5), (6, 31)]:
                        actual = size * (len(g)-n) - peg * (dg-d+penalty)
                        assert actual >= (SHARE if shared else EDGE)[peg][r][t]
                        if shared and r == 1 and (first == 'D' or z not in end):
                            assert actual >= {5: (-4, -8), 31: (-30, -51)}[peg][t]
                    counts['shared' if shared else 'edge'] += 1
        solve.cache_clear()
    print(n, counts['graphs'], counts['edge'], counts['shared'])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    branches = [Board(t) for n in range(1, 6) for t in trees(n)]
    assert len(branches) == 17
    for n in range(2, 5):
        check(n, branches)
