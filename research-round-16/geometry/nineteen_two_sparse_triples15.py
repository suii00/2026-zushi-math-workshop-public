"""Two selected sparse triples, and at most two original-anchored additions."""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product

from audit_low_usefulness import BASE, LINES, OLD, OLD_SET, OLD_SIGNS, ON, RICH, cross, population, side
from collinear_insert15 import insert
from collinear_nineteen15 import deletion_orbits, pivot_profile
from line_parameter_sweep15 import can_meet_fixed_lines_in_pencil
from nineteen_four_low_exterior15 import finite_hit, interleaved_masks
from seven_general15 import samples_on_line
from sixteen_five_four_sparse15 import base_line_scores, fixed_lines_pass, pencil_lines
from twenty_general15 import incidence


TRIPLES = ((0, 1, 2), (0, 3, 4))
EDGES = tuple(product((1, 2), (3, 4)))
RICH_SET = frozenset(RICH)
THIN = tuple(i for i in range(len(LINES)) if i not in RICH_SET)
ORIGIN = (0, 0, 1)


def edge_image(edges, perm):
    return tuple(sorted(tuple(sorted(perm[i] for i in pair)) for pair in edges))


def profiles(roles):
    possible = {(len(r), d) for r, thin in roles.values() for d in range(len(thin)+1)}
    symmetries = [pm for pm in permutations(range(5))
                  if sorted(tuple(sorted(pm[i] for i in t)) for t in TRIPLES) == list(TRIPLES)]
    for size in range(5):
        for edges in combinations(EDGES, size):
            if any(edge_image(edges, pm) < edges for pm in symmetries):
                continue
            stabilizer = [pm for pm in symmetries if edge_image(edges, pm) == edges]
            d = tuple(sum(v in e for e in edges) for v in range(5))
            for r in product(range(4), repeat=5):
                if sum(r)+len(edges) < 7 or r.count(3) > 1:
                    continue
                anchored = tuple(i for i in range(5) if r[i]+d[i] >= 2)
                if len(anchored) > 2 or sum(r[i] >= 2 or (r[i] == 1 and d[i] >= 2) for i in range(5)) > 2:
                    continue
                if any((r[i], d[i]) not in possible for i in range(5)):
                    continue
                if any(tuple(r[i] for i in pm) < r for pm in stabilizer):
                    continue
                assert anchored
                yield edges, r, d, anchored


@lru_cache(maxsize=200000)
def rich_at(p):
    return frozenset(i for i in RICH if not side(LINES[i], p))


@lru_cache(maxsize=100000)
def sparse_old(axis):
    indices = tuple(i for i, p in enumerate(OLD) if not side(axis, p))
    return indices[0] if len(indices) == 1 else None


@lru_cache(maxsize=None)
def sparse_through(p):
    result = []
    for i, q in enumerate(OLD):
        axis = cross(p, q)
        if axis is not None and sparse_old(axis) == i:
            result.append((axis, i))
    return tuple(result)


@lru_cache(maxsize=50000)
def rich_locations(axis):
    pts = {p for i in RICH if (p := finite_hit(axis, LINES[i])) is not None}
    return tuple(sorted(p for p in pts if len(rich_at(p)) == 1))


@lru_cache(maxsize=100000)
def thin_id(p, q):
    axis = cross(p, q)
    return LINE_INDEX.get(axis)


LINE_INDEX = {LINES[i]: i for i in THIN}


def assign_anchors(profile, pools, roles):
    edges, r, d, anchors = profile
    values = tuple(pools[r[i], d[i]] for i in anchors)
    for coords in product(*values):
        if len(set(coords)) != len(anchors):
            continue
        given = dict(zip(anchors, coords))
        if any(i in given and j in given and not roles[given[i]][1] & roles[given[j]][1] for i, j in edges):
            continue
        # Each shared original-rich line pays at least one pivot relative to
        # the incidence bound. The three central rich lines pay two.
        shared = roles[coords[0]][0] & roles[coords[1]][0] if len(coords) == 2 else frozenset()
        loss = sum(2 if not side(LINES[i], ORIGIN) else 1 for i in shared)
        if 2*(sum(r)+len(edges)+2)-loss >= 18:
            yield given


def fixed_axes(given, r):
    stems = tuple(tuple(given[i] for i in t if i in given) for t in TRIPLES)
    pools = []
    for found in stems:
        if len(found) >= 2:
            axis = cross(found[0], found[1])
            old = sparse_old(axis)
            pools.append(((axis, old),) if old is not None else ())
        else:
            pools.append(sparse_through(found[0]) if found else ())
    if all(stems):
        for (a, i), (b, j) in product(*pools):
            if i == j:
                continue
            center = finite_hit(a, b)
            if center is None or (0 in given and center != given[0]) or len(rich_at(center)) != r[0]:
                continue
            yield (a, b), (i, j), center
    else:
        if not r[0]:
            return
        located = 0 if stems[0] else 1
        for axis, i in pools[located]:
            for center in rich_locations(axis):
                for other, j in sparse_through(center):
                    if axis != other and i != j:
                        yield ((axis, other), (i, j), center) if located == 0 else ((other, axis), (j, i), center)


def thin_layouts(axes, given, edges, r):
    def axis(v):
        return axes[0 if v <= 2 else 1]

    def thin_options(u, v):
        if u in given and v in given:
            i = thin_id(given[u], given[v])
            source = () if i is None else (i,)
        elif u in given or v in given:
            anchor = given[u] if u in given else given[v]
            source = (i for i in THIN if not side(LINES[i], anchor))
        else:
            source = THIN
        for i in source:
            p = given[u] if u in given else finite_hit(axis(u), LINES[i])
            q = given[v] if v in given else finite_hit(axis(v), LINES[i])
            if p is not None and q is not None and p != q and len(rich_at(p)) == r[u] and len(rich_at(q)) == r[v]:
                yield i, p, q

    for choices in product(*(tuple(thin_options(u, v)) for u, v in edges)):
        fixed = dict(given)
        support = set()
        for (u, v), (i, p, q) in zip(edges, choices):
            fixed[u], fixed[v] = p, q
            support.add(i)
        if len(set(fixed.values())) == len(fixed):
            yield fixed, support


def all_locations(axes, given, r, disjoint):
    undecided = tuple(i for i in range(1, 5) if i not in given and r[i])
    assert all(r[i] == 1 for i in undecided)
    pools = tuple(rich_locations(axes[0 if i <= 2 else 1]) for i in undecided)
    living = set(given.values())
    supports = tuple(i for p in living for i in rich_at(p))
    if disjoint and len(set(supports)) != len(supports):
        return

    def visit(level, chosen, used):
        if level == len(undecided):
            yield {**given, **dict(zip(undecided, chosen))}
            return
        for q in pools[level]:
            hits = rich_at(q)
            if q in living or q in chosen or (disjoint and hits & used):
                continue
            yield from visit(level+1, (*chosen, q), used | hits)

    yield from visit(0, (), set(supports))


def incidence_cover(points, thin, masks, required):
    rich_counts = Counter(i for p in points for i in rich_at(p))
    loss = sum(2 if not side(LINES[i], ORIGIN) else 1 for i, n in rich_counts.items() if n >= 2)
    if loss > required:
        return None
    result = 0
    for i, n in rich_counts.items():
        if n > 2:
            return None
        result |= masks[i, n]
    for i in thin:
        result |= masks[i, 2]
    return result


@lru_cache(maxsize=80000)
def old_sides(axis):
    return tuple(side(axis, p) for p in OLD)


def exact_positions(axes, indices, fixed, thin_supports, full_count,
                    deletions, masks, hard_all, counts, eligible):
    cover = incidence_cover(fixed.values(), thin_supports, masks, 2*(full_count+2)-18)
    if cover is None:
        return
    mask = selected_deletions(cover, indices, hard_all, len(deletions), eligible)
    if not mask:
        return
    free = tuple(i for i in range(1, 5) if i not in fixed)
    assert len(free) <= 1
    points = tuple(fixed.values())
    directions = tuple(old_sides(axis) for axis in axes)
    while mask:
        bit = mask & -mask
        mask ^= bit
        dead, old, hard, _ = deletions[bit.bit_length()-1]
        if any(i in dead for i in indices) or 2*(full_count+2) < population(hard)+5:
            continue
        sides = tuple(sum(row)-sum(row[i] for i in dead)+sum(side(a, p) for p in points)
                      for a, row in zip(axes, directions))
        open_axis = 0 if free and free[0] <= 2 else 1
        if any(abs(v) not in ((1, 3) if free and j != open_axis else (2,))
               for j, v in enumerate(sides)):
            continue
        counts["located layouts", len(free)] += 1
        base = old + points
        if free:
            axis = axes[open_axis]
            if insert(base, axis, 1, 2) is None:
                continue
            for p in samples_on_line(axis, OLD + points):
                if p in OLD_SET or p in points or rich_at(p):
                    continue
                if any(thin_id(p, q) is not None for q in points):
                    continue
                if any(abs(v+side(a, p)) != 2 for a, v in zip(axes, sides)):
                    continue
                assert not fixed_lines_pass(base+(p,), 2), (dead, axes, fixed, p)
        else:
            assert not fixed_lines_pass(base, 2), (dead, axes, fixed)


def selected_deletions(cover, axial_ids, hard_all, width, eligible):
    every = (1 << width)-1
    for i in axial_ids:
        cover |= every << (i*width)
    missing = hard_all & ~cover
    while missing and eligible:
        eligible &= ~missing
        missing >>= width
    return eligible


def pencil_cases(profile, starting, roles, deletions, masks, hard_all, counts, active):
    edges, r, _, _ = profile
    if r[0] != 0 or len(starting) != 2:
        return
    labels = set(starting)
    if labels not in ({1, 2}, {3, 4}):
        return
    stationary = tuple(starting.values())
    assert ORIGIN in stationary and sum(r)+len(edges) == 7
    right = cross(*stationary)
    right_old = sparse_old(right)
    if right_old is None:
        return
    unoccupied = (1, 2) if labels == {3, 4} else (3, 4)
    incident = set().union(*(roles[p][0] for p in stationary))
    assert len(incident) == 5
    rich_choices = tuple(i for i in RICH if i not in incident)
    if edges:
        assert len(edges) == 1
        thin_anchor, other = sorted(edges[0], key=lambda i: i not in starting)
        one = unoccupied[0] if other == unoccupied[1] else unoccupied[1]
        cases = ((i, ((other, i), (one, j)))
                 for i in roles[starting[thin_anchor]][1] for j in rich_choices)
    else:
        cases = ((None, tuple(zip(unoccupied, pair))) for pair in combinations(rich_choices, 2))
    for arm, labels_lines in cases:
        cover = 0
        for i in incident:
            cover |= masks[i, 1]
        for _, i in labels_lines:
            cover |= masks[i, (2 if i == arm else 1)]
        carriers = (right, *(LINES[i] for _, i in labels_lines))
        for left_old, anchor in enumerate(OLD):
            if left_old == right_old:
                continue
            eligible = selected_deletions(cover, (left_old, right_old), hard_all,
                                          len(deletions), active(right, right_old))
            while eligible:
                bit = eligible & -eligible
                eligible ^= bit
                dead, old, hard, _ = deletions[bit.bit_length()-1]
                if left_old in dead or population(hard) != 13:
                    continue
                base = old + stationary
                counts["pencil cases", 0] += 1
                if not can_meet_fixed_lines_in_pencil(anchor, carriers, base_line_scores(base)[:24], 2):
                    continue
                for left in pencil_lines(carriers, base, anchor):
                    if sparse_old(left) != left_old or cross(left, right) is None:
                        continue
                    moving = tuple(finite_hit(left, t) for t in carriers)
                    if None in moving or len(set(base+moving)) != len(old)+5:
                        continue
                    if rich_at(moving[0]) or any(len(rich_at(p)) != r[v] for p, (v, _) in zip(moving[1:], labels_lines)):
                        continue
                    counts["pencil layouts", 0] += 1
                    assert not fixed_lines_pass(base+moving, 2), (dead, base, left, moving)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profiles", nargs=2, type=int, metavar=("FIRST", "LAST"),
                        help="check the indicated inclusive interval of profiles")
    parser.add_argument("--all-original", action="store_true", help="retain all 21 original points")
    args = parser.parse_args()
    points, rich, thin = incidence()
    roles = dict(zip(points, zip(rich, thin)))
    pools = {(r, d): tuple(p for p, (rv, ts) in roles.items() if len(rv) == r and len(ts) >= d)
             for r in range(4) for d in range(3) if r+d >= 2}
    cases = tuple(profiles(roles))
    if args.profiles and not 1 <= args.profiles[0] <= args.profiles[1] <= len(cases):
        parser.error("profile interval outside the catalogue")
    print("sparse incidence profiles", sorted(Counter(len(p[-1]) for p in cases).items()), flush=True)
    deletions = []
    for dead in ([()] if args.all_original else deletion_orbits()):
        old = tuple(p for i, p in enumerate(OLD) if i not in dead)
        hard, _ = pivot_profile(dead)
        rows = {i: (tuple(v for v in ON[i] if v not in dead), BASE[i]-sum(OLD_SIGNS[v][i] for v in dead))
                for i in range(len(LINES))}
        deletions.append((dead, old, hard, rows))
    hard_all, masks = interleaved_masks(deletions)
    counts = Counter()

    @lru_cache(maxsize=100000)
    def active(axis, old_id):
        row = old_sides(axis)
        score = sum(row)
        return sum(1 << j for j, (dead, *_rest) in enumerate(deletions)
                   if old_id not in dead and abs(score-sum(row[i] for i in dead)) <= 4)

    minimum = min(population(hard)+5 for _, _, hard, _ in deletions)
    for n, profile in enumerate(cases, 1):
        if args.profiles and not args.profiles[0] <= n <= args.profiles[1]:
            continue
        edges, r, _, _ = profile
        full_count = sum(r)+len(edges)
        if 2*(full_count+2) < minimum:
            continue
        for starting in assign_anchors(profile, pools, roles):
            pencil_cases(profile, starting, roles, deletions, masks, hard_all, counts, active)
            for axes, indices, center in fixed_axes(starting, r):
                eligible = active(axes[0], indices[0]) & active(axes[1], indices[1])
                if not eligible:
                    continue
                anchors = {**starting, 0: center}
                if len(set(anchors.values())) != len(anchors):
                    continue
                for known, thin in thin_layouts(axes, anchors, edges, r):
                    for fixed in all_locations(axes, known, r, full_count == 7):
                        exact_positions(axes, indices, fixed, thin, full_count,
                                        deletions, masks, hard_all, counts, eligible)
        print("profile", n, "finished", flush=True)
    print(sorted(counts.items()))
    print("successful layouts 0")


if __name__ == "__main__":
    main()
