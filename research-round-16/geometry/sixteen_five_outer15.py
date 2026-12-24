"""Five collinear new points: hard old covers saturating all three exterior hubs."""

from collections import Counter
from functools import lru_cache
from itertools import combinations

from audit_low_usefulness import LINES, OLD, ON, RICH, bits, meet, min_balance, population, side
from collinear_insert15 import insert
from seven_general15 import one_point_survives, possible_pivots
from sixteen_general_bound15 import ORIGIN, deletion_rows, pivot_masks
from sixteen_slim_minimum15 import deletion_orbits

OLD_JOIN = {frozenset(pair): i for i, points in enumerate(ON) for pair in combinations(points, 2)}


def pivot_profile(dead):
    hard, rows = deletion_rows(dead)
    pairs, axes = {}, {}
    for line, (order, score) in rows.items():
        relevant = bits(j for j, p in enumerate(order) if hard & (1 << p))
        if not relevant:
            continue

        def masks(r):
            return {bits(p for j, p in enumerate(order) if mask & (1 << j))
                    for mask, _ in pivot_masks(len(order), relevant, score, r)}

        if line in RICH:
            union = 0
            for mask in masks(2):
                union |= mask
            assert population(union) <= 2
            if union:
                pairs[line] = union
        axes[line] = masks(5)
        assert all(population(m) <= 3 for m in axes[line])
    return hard, rows, pairs, axes


def match(lines):
    if not lines:
        yield ()
        return
    first, *rest = lines
    for j, partner in enumerate(rest):
        for tail in match(rest[:j] + rest[j + 1:]):
            yield ((first, partner),) + tail


def incidence_plans(lines, joins):
    if joins == 0:
        for matching in match(lines):
            yield matching, lines
    elif joins == 1:
        for join in lines:
            transversals = tuple(i for i in lines if i != join)
            for pair in combinations(transversals, 2):
                a, b = (i for i in transversals if i not in pair)
                yield (pair, (join, a), (join, b)), transversals
    elif joins == 2:
        for i, j in combinations(lines, 2):
            a, b = (k for k in lines if k not in (i, j))
            yield ((i, j), (i, a), (j, b)), (a, b)
            yield ((i, j), (i, b), (j, a)), (a, b)


@lru_cache(None)
def layouts(axis, chosen, joins):
    options = set()
    for allocation, transversals in incidence_plans(chosen, joins):
        exterior = {meet(LINES[i], LINES[j]) for i, j in allocation}
        if None in exterior or ORIGIN in exterior or len(exterior) != 3:
            continue
        if any(not side(LINES[axis], p) for p in exterior):
            continue
        hits = {meet(LINES[i], LINES[axis]) for i in transversals}
        if None in hits or len(hits) > 5:
            continue
        fixed = tuple(sorted(exterior | hits))
        if all(sum(not side(LINES[i], p) for p in fixed) == 2 for i in chosen):
            options.add(fixed)
    return tuple(sorted(options))


def check_placements(dead, hard, rows, pairs, axis, chosen, joins, counts):
    old = tuple(p for i, p in enumerate(OLD) if i not in dead)
    for fixed in layouts(axis, chosen, joins):
        count = 8 - len(fixed)
        counts["fixed hub layouts", count] += 1
        moving = (axis,) * count
        remaining = hard
        for i in (*chosen, axis):
            candidates = hard & bits(rows[i][0]) if i == axis else pairs[i]
            remaining &= ~possible_pivots(old, fixed, moving, i, candidates, rows[i][1])
        if remaining:
            continue
        counts["located covers", count] += 1
        if min_balance(old + fixed) + count <= 2:
            continue
        counts["axis insertion", count] += 1
        if count == 1:
            assert not one_point_survives(old, fixed, axis, False), (dead, axis, chosen)
        else:
            assert count >= 2
            assert insert(old + fixed, LINES[axis], count, 3) is None, (dead, axis, chosen)


def main():
    census = Counter()
    totals = {s: Counter() for s in (10, 12, 14)}
    for dead in deletion_orbits():
        hard, rows, pairs, axes = pivot_profile(dead)
        size = population(hard)
        census[size] += 1
        if size == 16:
            continue
        joins = {10: 2, 12: 1, 14: 0}[size]
        n = 6 - joins
        counts = totals[size]
        for chosen in combinations(pairs, n):
            uncovered = hard
            for i in chosen:
                uncovered &= ~pairs[i]
            # With the saturated patterns chosen here, at least two hard pivots
            # are left, so the carrier must be an actual determined old line.
            assert population(uncovered) >= 2
            if population(uncovered) > 3:
                continue
            pts = [j for j in range(21) if uncovered & (1 << j)]
            axis = OLD_JOIN[frozenset(pts[:2])]
            if axis in chosen or not any(not uncovered & ~m for m in axes.get(axis, ())):
                continue
            counts["abstract covers", -1] += 1
            check_placements(dead, hard, rows, pairs, axis, chosen, joins, counts)
    assert sum(census.values()) == 6783
    print("Rotation orbit representatives by hard set size", sorted(census.items()))
    for s, c in totals.items():
        print("hard size", s, sorted(c.items()))


if __name__ == "__main__":
    main()
