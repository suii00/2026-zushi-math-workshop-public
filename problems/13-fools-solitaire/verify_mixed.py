"""Check the fixed-hole formula when some banana-tree branches have no leaves."""

from itertools import combinations_with_replacement

from verify_banana import board, exact_scores


# Number the short branches first and put the
# deficient branch first among branches of its type. Start with a hole at
# its plant. A token names the source, jumped vertex, and target in order.
INNER_STARTS = {
    (3, 3, True): 'r a1 b1 / b3 a3 r / a2 r a3',
    (3, 2, True): 'r a1 b1 / b3 a3 r / a2 r a3',
    (3, 2, False): 'r a3 b3 / b2 a2 r / a1 r a2 / c3 b3 a3',
    (3, 1, True): 'r a1 b1 / b3 a3 r / a2 r a3 / c2 b2 a2',
    (3, 1, False): 'r a2 b2 / c2 b2 a2 / b3 a3 r / a1 r a3',
    (3, 0, False): 'r a1 b1 / c1 b1 a1 / b3 a3 r / a2 r a3 / c2 b2 a2',
    (4, 4, True): 'r a1 b1 / b4 a4 r / a2 r a1 / b1 a1 r / a3 r a4',
    (4, 3, True): 'r a1 b1 / b4 a4 r / a2 r a1 / b1 a1 r / a3 r a4',
    (4, 3, False): 'r a4 b4 / b3 a3 r / a1 r a4 / b4 a4 r / a2 r a4',
    (4, 2, True): 'r a1 b1 / b3 a3 r / a2 r a1 / b4 a4 r / a1 r a4',
    (4, 2, False): 'r a3 b3 / b4 a4 r / a1 r a3 / b3 a3 r / a2 r a4',
    (4, 1, True): 'r a1 b1 / b3 a3 r / a2 r a3 / c2 b2 a2 / b4 a4 r / a2 r a4',
    (4, 1, False): 'r a2 b2 / b4 a4 r / a1 r a2 / b2 a2 r / a3 r a4 / c3 b3 a3',
    (4, 0, False): 'r a1 b1 / b4 a4 r / a2 r a1 / b1 a1 r / a3 r a4 / c2 b2 a2 / c3 b3 a3',
    (5, 3, True): 'r a1 b1 / b4 a4 r / a2 r a4 / b5 a5 r / a3 r a5',
    (5, 3, False): 'r a4 b4 / b3 a3 r / a1 r a3 / c4 b4 a4 / b5 a5 r / a2 r a5',
}


def expected_score(arms, hole):
    branches = len(arms)
    leaves = sum(len(arm) - 2 for arm in arms)
    long_branches = sum(len(arm) > 2 for arm in arms)
    score_limit = 3 * branches // 2 - long_branches
    if branches % 2 == 0:
        inner_hole = any(hole in arm[:2] for arm in arms)
        return leaves + min(branches, score_limit) - inner_hole
    favorable = any(hole == arm[0] or (len(arm) == 2 and hole == arm[1])
                    for arm in arms)
    return leaves + min(branches - (not favorable), score_limit)


def choose_pairs(arms, indices, marked=None):
    long = [i for i in indices if len(arms[i]) > 2]
    short = [i for i in indices if len(arms[i]) == 2]
    matched = min(len(long), len(short))
    pairs = list(zip(long[:matched], short[:matched]))
    remaining = long[matched:] + short[matched:]
    pairs.extend(zip(remaining[::2], remaining[1::2]))
    if marked is not None:
        selected = next(pair for pair in pairs if marked in pair)
        pairs.remove(selected)
        first, second = selected
        pairs.insert(0, selected if first == marked else (second, first))
    return pairs


def parking_moves(arms, first, second, leaf_hole=None):
    ai, bi, *_ = arms[first]
    aj, bj, *leaves = arms[second]
    opening = (bi, ai, 0) if leaf_hole is None else (ai, bi, leaf_hole)
    yield opening
    yield aj, 0, ai
    if leaves:
        yield leaves[0], bj, aj


def witness(arms, hole):
    indices = list(range(len(arms)))
    owner = next((i for i, arm in enumerate(arms) if hole in arm), None)
    short = [i for i in indices if len(arms[i]) == 2]
    long = [i for i in indices if len(arms[i]) > 2]
    odd = len(arms) % 2 == 1
    sparse = len(long) < len(short)
    if owner is None or hole in arms[owner][2:]:
        if odd:
            pool = short if sparse else long
            last = next(i for i in pool if i != owner)
            indices.remove(last)
        pairs = choose_pairs(arms, indices, owner)
        for first, second in pairs:
            yield from parking_moves(arms, first, second, hole if first == owner else None)
        if odd:
            final_trunk, final_plant, *_ = arms[last]
            yield final_plant, final_trunk, 0
            yield arms[pairs[0][0]][0], 0, final_trunk
        return

    # Choose three to five branches for the finite inner-hole cases. All other
    # branches remain full until the first jump exposes a root hole.
    same_type = short if owner in short else long
    same_type.remove(owner)
    same_type.insert(0, owner)
    if not odd:
        base_size = 4
        long_count = min(len(long), 4 - min(2, len(short)))
    elif sparse:
        long_count = min(2, len(long))
        base_size = 5 if long_count == 2 else 3
    else:
        base_size = 3
        long_count = 3 - min(1, len(short))
    short_count = base_size - long_count
    base = short[:short_count] + long[:long_count]
    if hole == arms[owner][0]:
        pool = short[:short_count] if odd and sparse else base
        defect = next(i for i in pool if i != owner)
    else:
        defect = owner
    defect_short = len(arms[defect]) == 2
    base.remove(defect)
    base.insert(0 if defect_short else short_count, defect)
    labels = {'r': 0}
    for i, branch in enumerate(base, 1):
        labels.update({f'{letter}{i}': v for letter, v in zip('abc', arms[branch])})
    moves = [tuple(labels[name] for name in step.split())
             for step in INNER_STARTS[base_size, short_count, defect_short].split('/')]
    if hole == arms[owner][0]:
        yield arms[defect][0], 0, hole
    else:
        yield moves[0]
    remaining = [i for i in indices if i not in base]
    for first, second in choose_pairs(arms, remaining):
        yield from parking_moves(arms, first, second)
    yield from moves[1:]


def replay(arms, paths, hole):
    legal_paths = set(paths)
    occupied = set(range(1 + sum(map(len, arms)))) - {hole}
    for x, y, z in witness(arms, hole):
        assert (x, y, z) in legal_paths and {x, y} <= occupied and z not in occupied
        occupied.difference_update((x, y))
        occupied.add(z)
    assert 0 not in occupied
    assert not any(x in occupied and y in occupied and z not in occupied for x, y, z in paths)
    assert len(occupied) == expected_score(arms, hole)


def main():
    trees = [counts for d in (3, 4, 5)
             for counts in combinations_with_replacement(range(3), d)]
    trees.extend((0,) * (d - long) + (1,) * long
                 for d in (6, 7) for long in range(d + 1))
    holes = 0
    for counts in trees:
        arms, paths = board(counts)
        expected = [expected_score(arms, h) for h in range(1 + sum(map(len, arms)))]
        assert exact_scores(arms, paths, symmetry=True) == expected, counts
        if len(expected) <= 14:
            assert exact_scores(arms, paths, symmetry=False) == expected, counts
        for h in range(len(expected)):
            replay(arms, paths, h)
        holes += len(expected)
    for counts in ((0, 4) * 12, (0, 0, 2, 4) * 6, (0, 1, 2, 3) * 6 + (5,)):
        arms, paths = board(counts)
        for h in range(1 + sum(map(len, arms))):
            replay(arms, paths, h)
    # For five branches with two long ones, rounding the even formula
    # would predict seven from the root. Exact search gives six instead.
    arms, paths = board((0, 0, 0, 1, 1))
    assert exact_scores(arms, paths, symmetry=False)[0] == 6
    print(f'Exact search and witness replay: {len(trees)} trees, {holes} initial holes.')
    print('Additional witness replay: all initial holes of 24- and 25-branch trees.')
    print('Odd-branch boundary: root-hole optimum 6 for (0, 0, 0, 1, 1).')


if __name__ == '__main__':
    main()
