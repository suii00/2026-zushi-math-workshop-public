"""Check fixed-hole Fool's solitaire on generalized banana trees (Python 3.9+)."""

from functools import lru_cache
from itertools import combinations_with_replacement


def board(leaf_counts):
    """Vertex 0 is the root. Each tuple contains a trunk, plant, and its leaves."""
    arms = []
    graph = [[]]
    for count in leaf_counts:
        start = len(graph)
        arm = tuple(range(start, start + 2 + count))
        arms.append(arm)
        trunk, plant, *leaves = arm
        graph.extend([] for _ in arm)
        for x, y in [(0, trunk), (trunk, plant)] + [(plant, leaf) for leaf in leaves]:
            graph[x].append(y)
            graph[y].append(x)
    paths = [(x, y, z) for y, neighbors in enumerate(graph)
             for x in neighbors for z in neighbors if x != z]
    return arms, paths


def predicted(arms, hole):
    d = len(arms)
    leaves = sum(len(arm) - 2 for arm in arms)
    inner = any(hole in arm[:2] for arm in arms)
    return leaves + (d - int(inner)) // 2


def witness(arms, hole):
    """Use one active leaf per arm and park the others."""
    active = [(a, b, hole if hole in leaves else leaves[0]) for a, b, *leaves in arms]
    order = list(range(len(arms)))
    moves = []

    def pair(i, j):
        ai, bi, _ = active[i]
        aj, bj, cj = active[j]
        moves.extend([(bi, ai, 0), (aj, 0, ai), (cj, bj, aj)])

    def finish(deficient, full):
        ai, bi, _ = active[full]
        moves.extend([(bi, ai, 0), (active[deficient][0], 0, ai)])

    inner = next((i for i, arm in enumerate(arms) if hole in arm[:2]), None)
    if inner is not None:
        ai, bi, _ = active[inner]
        if hole == ai:
            deficient = (inner + 1) % len(arms)
            moves.append((active[deficient][0], 0, ai))
        else:
            deficient = inner
            moves.append((0, ai, bi))
        aj, bj, cj = active[deficient]
        moves.append((cj, bj, aj))
        order.remove(deficient)
    else:
        leaf_arm = next((i for i, arm in enumerate(arms) if hole in arm[2:]), None)
        if leaf_arm is not None:
            order.remove(leaf_arm)
            order.insert(0, leaf_arm)

    for i, j in zip(order[::2], order[1::2]):
        pair(i, j)
        if inner is None:
            deficient = j
    if len(order) % 2:
        finish(deficient, order[-1])
    if inner is None and hole != 0:
        ai, bi, ci = active[order[0]]
        moves[0] = (ai, bi, ci)
    return moves


def replay(arms, paths, hole):
    legal_paths = set(paths)
    occupied = set(range(1 + sum(map(len, arms)))) - {hole}
    for x, y, z in witness(arms, hole):
        assert (x, y, z) in legal_paths and x in occupied and y in occupied and z not in occupied
        occupied.remove(x)
        occupied.remove(y)
        occupied.add(z)
    assert not any(x in occupied and y in occupied and z not in occupied for x, y, z in paths)
    assert 0 not in occupied and all(arm[1] not in occupied for arm in arms)
    assert len(occupied) == predicted(arms, hole)


def exact_scores(arms, paths, symmetry):
    """A full move search. Optional canonicalization only permutes indistinguishable vertices."""
    full = (1 << (1 + sum(map(len, arms)))) - 1
    moves = [(1 << x | 1 << y, 1 << z) for x, y, z in paths]
    leaf_masks = [sum(1 << x for x in arm[2:]) for arm in arms]
    by_size = {}
    for i, arm in enumerate(arms):
        by_size.setdefault(len(arm), []).append(i)

    def canonical(s):
        if not symmetry:
            return s
        result = s & 1
        for indices in by_size.values():
            records = sorted(((s >> arms[i][0]) & 3, bin(s & leaf_masks[i]).count("1"))
                             for i in indices)
            for i, (inner, leaf_count) in zip(indices, records):
                offset = arms[i][0]
                result |= inner << offset
                result |= ((1 << leaf_count) - 1) << (offset + 2)
        return result

    @lru_cache(None)
    def best(s):
        children = {canonical(s ^ taken ^ target) for taken, target in moves
                    if s & taken == taken and not s & target}
        if not children:
            return bin(s).count("1")
        return max(best(child) for child in children)

    return [best(canonical(full ^ (1 << h))) for h in range(full.bit_length())]


def main():
    trees = [sizes for d in (3, 4) for sizes in combinations_with_replacement((1, 2, 3), d)]
    trees.extend([(1,) * d for d in range(5, 11)])
    positions = 0
    for sizes in trees:
        arms, paths = board(sizes)
        expected = [predicted(arms, h) for h in range(1 + sum(map(len, arms)))]
        assert exact_scores(arms, paths, symmetry=True) == expected, sizes
        if len(expected) <= 14:
            assert exact_scores(arms, paths, symmetry=False) == expected, sizes
        for h in range(len(expected)):
            replay(arms, paths, h)
        positions += len(expected)
    big_arms, paths = board((1, 3, 5, 2, 4) * 5)
    for h in range(1 + sum(map(len, big_arms))):
        replay(big_arms, paths, h)
    print(f"Exact search and witness replay: {len(trees)} trees, {positions} initial holes.")
    print("Additional witness replay: 25 unequal-sized arms, 126 initial holes.")


if __name__ == "__main__":
    main()
