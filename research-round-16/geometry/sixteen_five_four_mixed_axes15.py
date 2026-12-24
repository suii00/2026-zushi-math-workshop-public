"""Shared five-plus-four axes with one supported and one sparse carrier."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations

from audit_low_usefulness import LINES, OLD, OLD_SET, RICH, bits, cross, meet, population, side
from line_parameter_sweep15 import can_meet_fixed_lines, can_meet_fixed_lines_in_pencil
from sixteen_five_four_axes15 import masks, union
from sixteen_five_four_sparse15 import (allowed, base_line_scores, candidate_axes, check_origin_sparse_four_axis,
                                        check_rich_geometry, collision_points, fixed_lines_pass, hits, layouts,
                                        five_second_axes, locate, pencil_lines, same_ray,
                                        sparse_first_five)
from sixteen_general_bound15 import ORIGIN, deletion_rows
from sixteen_slim_minimum15 import deletion_orbits


LINE_INDEX = {line: i for i, line in enumerate(LINES)}


def pivot_subsets(order, score, hard, number):
    all_masks = masks(order, score, hard, number)
    assert all(population(m) <= 3 for m in all_masks)
    return all_masks


def supported_choices(hard, rows):
    return {n: {i: pivot_subsets(order, score, hard, n) for i, (order, score) in rows.items()}
            for n in (4, 5)}


def sparse_cover(line, old, needed, number):
    if not needed:
        return True
    on_line = tuple(p for p in old if not side(line, p))
    if len(on_line) != 1:
        return False
    score = sum(side(line, p) for p in old)
    return any(not needed & ~m for m in masks((OLD.index(on_line[0]),), score, needed, number))


def finite_choices(selected, needed, old, retained, choices):
    for supported_count, sparse_count in ((5, 4), (4, 5)):
        for sparse_old in (*retained, None):
            sparse_needed = needed & (1 << sparse_old) if sparse_old is not None else 0
            supported_needed = needed & ~sparse_needed
            assert supported_needed
            for j, cover in choices[supported_count][supported_needed & -supported_needed].items():
                if not any(not supported_needed & ~m for m in cover):
                    continue
                supported = LINES[j]
                for sparse in candidate_axes(selected, sparse_old):
                    if sum(not side(sparse, p) for p in old) != (sparse_old is not None):
                        continue
                    if not sparse_cover(sparse, old, sparse_needed, sparse_count):
                        continue
                    axis = (supported, sparse) if supported_count == 5 else (sparse, supported)
                    if (location := locate(selected, *axis)) is not None:
                        yield (*axis, *location)


def pencil_choices(selected, needed, old, choices):
    """Remaining sparse first axes determined by one anchor and a pencil parameter."""
    n = len(selected)
    if n == 4:
        anchors = tuple((OLD[i], needed ^ (1 << i)) for i in range(len(OLD)) if needed & (1 << i))
        retained_on_first = 1
    else:
        anchors = tuple((q, needed) for q in collision_points(selected))
        retained_on_first = 0
    for anchor, pending in anchors:
        for j, cover in choices[4][pending & -pending].items():
            if not any(not pending & ~m for m in cover):
                continue
            second = LINES[j]
            if not side(second, anchor):
                continue
            right = hits(second, selected)
            if right is None or len(right) not in (2, 3):
                continue
            base = tuple(sorted(OLD_SET | right | {anchor}))
            carriers = tuple(LINES[i] for i in selected) + (second,)
            for first in pencil_lines(carriers, base, anchor):
                if sum(not side(first, p) for p in old) != retained_on_first:
                    continue
                location = locate(selected, first, second)
                if location is None:
                    continue
                left = hits(first, selected)
                if n == 4:
                    if len(left) != 4 or not same_ray(first, anchor,
                                                      (p for p in location[0] if not side(first, p))):
                        continue
                elif len(left) != 4 and not (len(left) == 3 and anchor == ORIGIN):
                    continue
                if fixed_lines_pass(old + location[0], 3-len(location[1])):
                    yield (first, second, *location)


def check_six(selected, needed, old, known):
    for first, second, fixed, moving in layouts(selected, ()):
        for s, w, snew, wnew in ((first, second, 5, 4), (second, first, 4, 5)):
            idx = LINE_INDEX.get(s)
            if idx is None or idx not in known[snew]:
                continue
            if sum(not side(w, p) for p in old) > 1:
                continue
            sparse_needed = bits(i for i, p in enumerate(OLD) if needed & (1 << i) and not side(w, p))
            if not sparse_cover(w, old, sparse_needed, wnew):
                continue
            if any(not (needed & ~sparse_needed) & ~m for m in known[snew][idx]):
                yield first, second, fixed, moving


@cache
def supported_first_five(selected):
    return tuple((j, line) for j, line in enumerate(LINES)
                 if (ps := hits(line, selected)) is not None and len(ps) <= 4)


def check_ten_five(selected, needed, old, retained, known, counts):
    for second, right in five_second_axes(selected):
        second_old = sum(not side(second, p) for p in old)
        left_needed = tuple(i for i in retained if needed & (1 << i) and side(second, OLD[i]))
        left_mask = bits(left_needed)
        second_need = needed ^ left_mask
        if second_old >= 2:
            if len(left_needed) > 1:
                continue
            masks = known[4][LINE_INDEX[second]]
            if any(not second_need & ~m for m in masks):
                yield from sparse_first_five(old, retained, selected, second, right, left_needed, counts)
        else:
            if ORIGIN in right and not second_old:
                continue
            if not sparse_cover(second, old, second_need, 4):
                continue
            if len(left_needed) > 3:
                continue
            for i, first in supported_first_five(selected):
                if i not in known[5] or not any(not left_mask & ~m for m in known[5][i]):
                    continue
                loc = locate(selected, first, second)
                if loc is not None:
                    counts["covered layouts", 10, 5] += 1
                    if allowed(old, *loc):
                        yield first, second, *loc


def check_ten_three(selected, needed, old, retained, choices, counts):
    carriers = tuple(LINES[i] for i in selected)
    exhausted = tuple(i for i in selected if sum(not side(LINES[i], p) for p in old) < 5)
    extra = {q for i in exhausted for j in RICH if i != j
             if (q := meet(LINES[i], LINES[j])) is not None}
    for i in retained:
        pivot = 1 << i
        if not needed & pivot:
            continue
        anchor = OLD[i]
        pending = needed ^ pivot
        for n in (4, 5):
            for j, cover in choices[n][pending & -pending].items():
                if not any(not pending & ~m for m in cover):
                    continue
                dense = LINES[j]
                occupied = hits(dense, selected)
                if occupied is None or not side(dense, anchor):
                    continue
                finite_axes = set(candidate_axes(selected, i))
                if len(exhausted) >= 2:
                    finite_axes.update(cross(anchor, q) for q in extra)
                    pencil_axes = ()
                else:
                    stationary = tuple(sorted(OLD_SET | occupied))
                    pencil_axes = pencil_lines((*carriers, dense), stationary, anchor)
                for axes, finite in ((sorted(finite_axes), True), (pencil_axes, False)):
                    for sparse in axes:
                        if sum(not side(sparse, p) for p in old) != 1:
                            continue
                        a, b = (dense, sparse) if n == 5 else (sparse, dense)
                        loc = locate(selected, a, b)
                        if loc is None or not same_ray(sparse, anchor, (p for p in loc[0] if not side(sparse, p))):
                            continue
                        if finite:
                            counts["located templates", 10, 3] += 1
                            if allowed(old, *loc):
                                yield a, b, *loc
                        elif fixed_lines_pass(old + loc[0], 3-len(loc[1])):
                            yield a, b, *loc


def check_four_pencil(selected, old, dense, anchor, sparse_is_first, old_anchor, require_end, counts):
    fixed_hits = hits(dense, selected)
    if fixed_hits is None or not side(dense, anchor):
        return
    if not old_anchor and not sparse_is_first and anchor == ORIGIN:
        return
    carriers = tuple(LINES[i] for i in selected) + (dense,)
    base = tuple(sorted(set(old) | fixed_hits | {anchor}))
    mobiles = tuple(line for line in carriers if side(line, anchor))
    first_slots = 4 if sparse_is_first else 3
    second_slots = 7-first_slots
    sparse_hits = len(mobiles) - old_anchor
    free = 7 - sparse_hits - len(fixed_hits)
    if free < 0 or sparse_hits > first_slots or len(fixed_hits) > second_slots:
        return

    counts["pencil contexts", 10, 4] += 1
    if not can_meet_fixed_lines_in_pencil(anchor, mobiles, base_line_scores(base)[:24], 3-free):
        return
    for axis in pencil_lines(carriers, base, anchor):
        if sum(not side(axis, p) for p in old) != old_anchor:
            continue
        axis_hits = hits(axis, selected)
        if axis_hits is None or len(axis_hits) != sparse_hits:
            continue
        a, b = (axis, dense) if sparse_is_first else (dense, axis)
        loc = locate(selected, a, b)
        if loc is None:
            continue
        if require_end and not same_ray(axis, anchor, (p for p in loc[0] if not side(axis, p))):
            continue
        if fixed_lines_pass(old + loc[0], 3-len(loc[1])):
            yield a, b, *loc


def check_ten_four(selected, needed, old, retained, choices, counts):
    for a, b, fixed, moving in finite_choices(selected, needed, old, retained, choices):
        counts["located templates", 10, 4] += 1
        if allowed(old, fixed, moving):
            yield a, b, fixed, moving

    for n in (4, 5):
        for j, masks in choices[n][needed & -needed].items():
            if not any(not needed & ~m for m in masks):
                continue
            dense = LINES[j]
            for anchor in collision_points(selected):
                yield from check_four_pencil(selected, old, dense, anchor, n == 4, False, False, counts)
            if n == 4 and (right := hits(dense, selected)) is not None and len(right) <= 3:
                # With no selected collision L has four distinct hits, and the
                # known M in these contexts has three. All five movers are on L.
                assert len(right) == 3
                fixed = old + tuple(sorted(right))
                carriers = tuple(LINES[i] for i in (*selected, j))
                possible, _ = can_meet_fixed_lines(carriers, base_line_scores(fixed)[:16], 3)
                counts["unanchored contexts", 10, 4] += 1
                if possible:
                    yield None, dense, tuple(sorted(right)), ()

    # With one old point and no selected collision the sparse axis must be L.
    for i in retained:
        pending = needed & ~(1 << i)
        for j, masks in choices[4][pending & -pending].items():
            if not any(not pending & ~m for m in masks):
                continue
            yield from check_four_pencil(selected, old, LINES[j], OLD[i], True,
                                          True, bool(needed & (1 << i)), counts)


def prepare_choices(known, hard):
    """Index known carriers by a possible hard pivot to limit layout generation."""
    return {n: {1 << i: {j: ms for j, ms in known[n].items() if union(ms) & (1 << i)}
                for i in range(len(OLD)) if hard & (1 << i)} for n in (4, 5)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--minimum-hard", type=int, choices=(10, 12, 14, 16), default=10)
    parser.add_argument("--transversals", type=int, choices=(3, 4, 5, 6))
    args = parser.parse_args()
    print("geometry-only crossing arrangements", sorted(check_rich_geometry().items()), flush=True)
    check_origin_sparse_four_axis()
    counts = Counter()
    unresolved = set()
    for dead in deletion_orbits():
        hard, rows = deletion_rows(dead)
        size = population(hard)
        if size < args.minimum_hard:
            continue
        counts["deletions", size, 0] += 1
        old = tuple(p for i, p in enumerate(OLD) if i not in dead)
        retained = tuple(i for i in range(len(OLD)) if i not in dead)
        pairs = {i: cover for i in RICH if i in rows
                 if (cover := union(masks(*rows[i], hard, 2)))}
        assert all(population(m) <= 2 for m in pairs.values())
        known = supported_choices(hard, rows)
        choices = prepare_choices(known, hard)
        seen = set()
        for n in range((size-3)//2, 7):
            if args.transversals is not None and n != args.transversals:
                continue
            possible = (i for i, cover in pairs.items() if size < 2*n+4 or population(cover) == 2)
            for selected in combinations(possible, n):
                needed = hard & ~union(pairs[i] for i in selected)
                if population(needed) > 4:
                    continue
                counts["transversal covers", size, n] += 1
                if n == 3:
                    for first, second, fixed, moving in check_ten_three(selected, needed, old, retained, choices, counts):
                        unresolved.add((dead, first, second, fixed, moving, n))
                    continue
                if size == 10 and n == 4:
                    for first, second, fixed, moving in check_ten_four(selected, needed, old, retained, choices, counts):
                        unresolved.add((dead, first, second, fixed, moving, n))
                    continue
                if size == 10 and n == 5:
                    for first, second, fixed, moving in check_ten_five(selected, needed, old, retained, known, counts):
                        unresolved.add((dead, first, second, fixed, moving, n))
                    continue
                if n == 6:
                    candidates = check_six(selected, needed, old, known)
                else:
                    candidates = finite_choices(selected, needed, old, retained, choices)
                for first, second, fixed, moving in candidates:
                    signature = fixed, moving
                    if signature in seen:
                        continue
                    seen.add(signature)
                    counts["located templates", size, n] += 1
                    if allowed(old, fixed, moving):
                        unresolved.add((dead, first, second, fixed, moving, n))
                single_anchor = n == 4 or (n == 5 and population(needed) <= 3)
                if size == 12 and single_anchor:
                    for first, second, fixed, moving in pencil_choices(selected, needed, old, choices):
                        unresolved.add((dead, first, second, fixed, moving, n))
    for row, count in sorted(counts.items()):
        print(row, count)
    print("unresolved templates", len(unresolved))
    for row in sorted(unresolved, key=str):
        print("unresolved", row)
    assert not unresolved


if __name__ == "__main__":
    main()
