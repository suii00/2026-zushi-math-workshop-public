"""Factor the exact one-jump-at-the-bridge optimum into two rooted games."""

from collections import Counter
from functools import cache
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "problems/13-fools-solitaire"))
from verify_radius_three import all_distances, grow, independence


def rooted_side(tree, root, other):
    vertices = [root] + sorted(all_distances_cut(tree, root, other) - {root})
    index = {v: i for i, v in enumerate(vertices)}
    return tuple(tuple(index[w] for w in tree[v] if w in index) for v in vertices)


def all_distances_cut(tree, start, blocked):
    seen = {blocked}
    queue = [start]
    for v in queue:
        if v not in seen:
            seen.add(v)
            queue.extend(w for w in tree[v] if w not in seen)
    return seen - {blocked}


def side_tables(adj):
    full = (1 << len(adj)) - 1
    moves = [(1 << x | 1 << y, 1 << z) for y, neighbors in enumerate(adj)
             for x in neighbors for z in neighbors if x != z]

    def children(state):
        for take, land in moves:
            if state & take == take and not state & land:
                yield state ^ take ^ land

    @cache
    def terminal(state):
        # Entries are the best sizes with root empty and occupied respectively.
        best = [-1, -1]
        for child in children(state):
            for root_filled, size in enumerate(terminal(child)):
                best[root_filled] = max(best[root_filled], size)
        if all(not (state >> v & 1 and state >> w & 1)
               for v, neighbors in enumerate(adj) for w in neighbors):
            best[state & 1] = bin(state).count("1")
        return tuple(best)

    before = {full ^ (1 << hole) for hole in range(len(adj))}
    pending = list(before)
    for state in pending:
        for child in children(state):
            if child not in before:
                before.add(child)
                pending.append(child)
    return full, before, terminal


def one_cross(first, second):
    best = -1
    for sender, receiver in [(first, second), (second, first)]:
        full, _, sender_terminal = side_tables(sender)
        _, before, receiver_terminal = side_tables(receiver)
        for state in before:
            transitions = (
                [(full ^ 1, state ^ 1 ^ (1 << w))
                 for w in receiver[0] if not state >> w & 1]
                if state & 1 else
                [(full ^ 1 ^ (1 << w), state | 1) for w in sender[0]]
            )
            for a, b in transitions:
                for j, u in enumerate(sender_terminal(a)):
                    for k, v in enumerate(receiver_terminal(b)):
                        if j + k <= 1 and min(u, v) >= 0:
                            best = max(best, u + v)
    return best


if __name__ == "__main__":
    max_vertices = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    trees = [[[1], [0]]]
    for n in range(2, max_vertices + 1):
        margins = Counter()
        for tree in trees:
            eccentricities = [max(all_distances(tree, v).values()) for v in range(n)]
            if max(eccentricities) != 7:
                continue
            a, b = (v for v, e in enumerate(eccentricities) if e == 4)
            sides = rooted_side(tree, a, b), rooted_side(tree, b, a)
            margins[one_cross(*sides) - (independence(tree) + 1) // 2] += 1
        if margins:
            print(n, sum(margins.values()), dict(sorted(margins.items())), flush=True)
            assert min(margins) >= 0
        if n < max_vertices:
            trees = grow(trees)
