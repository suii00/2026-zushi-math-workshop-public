"""Audit the conflict repair and feedback vertex bounds on small labelled graphs."""

from collections import Counter
from itertools import combinations

from check_slope import components, independent, solve


def subsets(vertices):
    for size in range(len(vertices)+1):
        for part in combinations(vertices, size):
            yield frozenset(part)


def graph(n, edges):
    return tuple(frozenset(j for j in range(n) if i != j and
                           (min(i, j), max(i, j)) in edges) for i in range(n))


def repair(tree, adj, start, cover):
    assert independent(tree, start)
    pegs = set(start)
    moves = 0

    def jump(a, b, c):
        nonlocal moves
        assert a in adj[b] and c in adj[b] and len({a, b, c}) == 3
        assert {a, b} <= pegs and c not in pegs
        pegs.symmetric_difference_update({a, b, c})
        moves += 1

    while not independent(adj, pegs):
        conflicts = {(i, j) for i in pegs for j in pegs & adj[i]}
        assert all(i in cover or j in cover for i, j in conflicts)
        a, b = min((i, j) for i, j in conflicts if i in cover)
        c = min(tree[b])
        jump(a, b, c)
        if pegs & adj[c]:
            jump(min(pegs & adj[c]), c, b)
        assert independent(tree, pegs)
        remaining = {(i, j) for i in pegs for j in pegs & adj[i]}
        assert remaining <= {(i, j) for i, j in conflicts if a not in (i, j)}
    assert moves <= 2 * len(cover)
    return moves


def audit(n):
    all_v = frozenset(range(n))
    parts = list(subsets(all_v))
    stats = Counter()
    for edges in subsets(list(combinations(range(n), 2))):
        adj = graph(n, edges)
        if len(list(components(adj, all_v))) != 1:
            continue
        stats["graphs"] += 1

        # Count edges in the induced complement to test whether it is a forest.
        def feedback(s):
            keep = all_v - s
            size = sum(len(adj[v] & keep) for v in keep) // 2
            return size == len(keep) - len(list(components(adj, keep)))

        f = min(len(s) for s in parts if feedback(s))
        sets = [s for s in parts if len(s) == f and feedback(s)]
        seen = set()
        values = [solve(adj, all_v, x)[:2] for x in all_v]
        for a, m in values:
            assert 31*(a+m-n) <= 6*n-1+62*f
        for chosen in combinations(edges, n-1):
            tree = graph(n, chosen)
            if len(list(components(tree, all_v))) != 1:
                continue
            stats["trees"] += 1
            possible = [s for s in sets
                        if all(i in s or j in s for i, j in edges.difference(chosen))]
            seen.update(possible)
            for pegs in parts:
                if not independent(tree, pegs):
                    continue
                covers = [s for s in parts if s <= pegs and independent(adj, pegs-s)]
                assert all(len(covers[0]) <= len(s) for s in possible)
                used = repair(tree, adj, pegs, covers[0])
                stats["repairs"] += 1
                stats["two"] += used == 2 and len(covers[0]) == 1
            for x, (_, m) in enumerate(values):
                _, old, end, _ = solve(tree, all_v, x)
                for s in possible:
                    assert m <= old + repair(tree, adj, end, s)
                    stats["plays"] += 1
        assert seen == set(sets)
    print(n, *[stats[k] for k in ("graphs", "trees", "repairs", "two", "plays")])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for order in range(1, 6):
        audit(order)
