"""Minimum central-edge crossings needed to leave at least half alpha, diameter 7."""
import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "problems/13-fools-solitaire"))
from verify_radius_three import all_distances, grow, independence  # noqa: E402


def solve(tree, centers):
    needed = (independence(tree) + 1) // 2
    bridge = frozenset(centers)
    moves = []
    for y, neighbors in enumerate(tree):
        for x in neighbors:
            for z in neighbors:
                if x != z:
                    crosses = bridge == {x, y} or bridge == {y, z}
                    moves.append(((1 << x) | (1 << y), 1 << z, int(crosses)))
    infinity = len(tree) + 1

    @lru_cache(None)
    def lowest_cost(state):
        if bin(state).count("1") < needed:
            return infinity
        children = [cost + lowest_cost(state ^ take ^ land)
                    for take, land, cost in moves if state & take == take and not state & land]
        return min(children, default=0)

    full = (1 << len(tree)) - 1
    return min(lowest_cost(full ^ (1 << hole)) for hole in range(len(tree)))


if __name__ == "__main__":
    trees = [[[1], [0]]]
    for n in range(2, 13):
        counts = Counter()
        for tree in trees:
            ecc = [max(all_distances(tree, v).values()) for v in range(n)]
            if max(ecc) == 7:
                centers = [v for v in range(n) if ecc[v] == 4]
                assert len(centers) == 2 and centers[1] in tree[centers[0]]
                cost = solve(tree, centers)
                counts[cost if cost <= n else "unreachable"] += 1
        if counts:
            print(n, dict(sorted(counts.items())))
        if n < 12:
            trees = grow(trees)
