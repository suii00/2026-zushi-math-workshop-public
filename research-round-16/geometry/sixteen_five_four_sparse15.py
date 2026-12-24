"""Two shared five-plus-four axes with at most one retained point each."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache, lru_cache
from itertools import combinations, permutations, product

from audit_low_usefulness import LINES, OLD, OLD_SET, ON, RICH, bits, cross, meet, population, side
from collinear_insert15 import insert
from line_parameter_sweep15 import can_meet_fixed_lines_in_pencil
from mixed_axis_sweep15 import may_pass
from seven_general15 import samples_on_line
from sixteen_five_four_axes15 import masks, union
from sixteen_general_bound15 import CENTRAL, ORIGIN, deletion_rows
from sixteen_slim_minimum15 import deletion_orbits


@cache
def collision_points(selected):
    return tuple(sorted({point for i, j in combinations(selected, 2)
                         if (point := meet(LINES[i], LINES[j])) is not None}))


@cache
def hits(axis, selected):
    points = frozenset(meet(axis, LINES[i]) for i in selected)
    return None if None in points else points


@cache
def candidate_axes(selected, hard_pivot):
    collisions = collision_points(selected)
    anchors = combinations(collisions, 2) if hard_pivot is None else (
        (OLD[hard_pivot], q) for q in collisions)
    return tuple(sorted({axis for p, q in anchors if (axis := cross(p, q)) is not None
                         if hits(axis, selected) is not None}))


@cache
def layouts(selected, required):
    if not required:
        axes = candidate_axes(selected, None)
        candidates = permutations(axes, 2)
    else:
        candidates = (pair for i, j in permutations(required, 2)
                      for pair in product(candidate_axes(selected, i), candidate_axes(selected, j)))
    layouts = set()
    for first, second in candidates:
        if (located := locate(selected, first, second)) is not None:
            layouts.add((first, second, *located))
    return tuple(sorted(layouts))


def locate(selected, first, second):
    left, right = hits(first, selected), hits(second, selected)
    if left is None or right is None or len(left) > 4 or len(right) > 3 or left & right:
        return None
    center = meet(first, second)
    if center is None or center in left or center in right:
        return None
    fixed = tuple(sorted(left | right | {center}))
    moving = (first,) * (4 - len(left)) + (second,) * (3 - len(right))
    return fixed, moving


@lru_cache(maxsize=2048)
def pencil_lines(carriers, fixed, anchor=ORIGIN):
    """Every event line and interval for a pencil through a finite point."""
    events = set()
    px, py, pz = anchor

    def mark(p):
        if p:
            x, y, z = p
            dx = x*pz-px*z
            if dx:
                events.add(Fraction(y*pz-py*z, dx))

    for p in (*OLD, *fixed):
        mark(p)
    for a, b, _ in carriers:
        if b:
            events.add(Fraction(-a, b))
    for a, b in combinations(carriers, 2):
        mark(cross(a, b))
    fixed_lines = {cross(p, q) for p, q in combinations(fixed, 2)}
    for a, b in product(carriers, fixed_lines):
        mark(cross(a, b))
    cuts = sorted(events)
    lines = [(pz, 0, -px)]
    for t in (*cuts, cuts[0]-1, cuts[-1]+1, *((u+v)/2 for u, v in zip(cuts, cuts[1:]))):
        a, b = t.numerator, t.denominator
        lines.append((a*pz, -b*pz, b*py-a*px))
    return tuple(lines)


def allowed(old, fixed, moving):
    known = old + fixed
    if not fixed_lines_pass(known, 3-len(moving)):
        return False
    if not moving:
        return True
    if len(moving) == 1:
        return any(fixed_lines_pass(known + (q,), 3)
                   for q in samples_on_line(moving[0], OLD + fixed)
                   if q not in OLD_SET and q not in fixed)
    counts = Counter(moving).most_common()
    if len(counts) == 1:
        return insert(known, moving[0], len(moving), 3) is not None
    (axis, n), (other, k) = counts
    assert k <= 2
    return may_pass(known, axis, n, other, other if k == 2 else None)


def old_pivot_pencils(old, selected, required, counts):
    """Four distinct hits on L may provide no second fixed anchor there."""
    carriers = tuple(LINES[i] for i in selected)
    exhausted = tuple(i for i in selected if sum(not side(LINES[i], p) for p in old) < 5)
    extra_collisions = {q for i in exhausted for j in RICH if i != j
                        if (q := meet(LINES[i], LINES[j])) is not None}
    for i, j in permutations(required, 2):
        anchor = OLD[i]
        for second in candidate_axes(selected, j):
            if not side(second, anchor) or sum(not side(second, p) for p in old) > 1:
                continue
            right = hits(second, selected)
            if len(right) not in (2, 3):
                continue
            # On a one-old-point axis, that old pivot must be at a ray end.
            if not same_ray(second, OLD[j], right):
                continue
            counts["hard-old pencils", 10, len(right)] += 1
            if len(exhausted) >= 2:
                # A saturated transverse line with at most four retained points
                # has only its two old endpoint pivots. At most one new point
                # can pivot on L, so a second exhausted hit uses another rich line.
                first_axes = tuple(cross(anchor, q) for q in sorted(extra_collisions))
            else:
                fixed = tuple(sorted(set(old) | right))
                first_axes = pencil_lines((*carriers, second), fixed, anchor)
            for first in first_axes:
                if sum(not side(first, p) for p in old) > 1:
                    continue
                left = hits(first, selected)
                center = meet(first, second)
                if left is None or len(left) != 4 or left & right:
                    continue
                if center is None or center in left or center in right:
                    continue
                if not same_ray(first, anchor, left | {center}) or not same_ray(second, OLD[j], right | {center}):
                    continue
                located = tuple(sorted(left | right | {center}))
                if fixed_lines_pass(old + located, len(right)):
                    yield first, second, located, (second,) * (3-len(right))


def same_ray(axis, anchor, points):
    x, y, z = anchor
    a, b, _ = axis
    return len({b*(u*z-x*w)-a*(v*z-y*w) > 0 for u, v, w in points}) == 1


def fixed_lines_pass(points, minimum):
    if minimum <= 0:
        return True
    seen = set()
    for p, q in combinations(points, 2):
        line = cross(p, q)
        if line in seen:
            continue
        seen.add(line)
        if abs(sum(side(line, r) for r in points)) < minimum:
            return False
    return True


@lru_cache(maxsize=4096)
def base_line_scores(points):
    scores = [(line, sum(side(line, p) for p in points))
              for line in {cross(p, q) for p, q in combinations(points, 2)}]
    return tuple(sorted(scores, key=lambda row: abs(row[1])))


def base_lines_pass(profile, additions, minimum):
    return all(abs(score) >= minimum+len(additions) or
               abs(score + sum(side(line, p) for p in additions)) >= minimum
               for line, score in profile)


def check_origin_sparse_four_axis():
    """The origin cannot have a rotation witness when M has no retained points."""
    assert [i for i, line in enumerate(LINES) if not side(line, ORIGIN)] == CENTRAL
    for i in CENTRAL:
        assert len(ON[i]) == 3
        assert not same_ray(LINES[i], ORIGIN, (OLD[j] for j in ON[i]))


@cache
def five_second_axes(selected):
    candidates = set(candidate_axes(selected, None))
    if set(CENTRAL) <= set(selected):
        candidates.update(cross(ORIGIN, p) for p in OLD)
    return tuple((axis, ps) for axis in sorted(candidates)
                 if (ps := hits(axis, selected)) is not None and len(ps) in (2, 3))


def ten_sparse_five(old, retained, selected, needed, counts):
    """Any sparse M is fixed, and L may be a pencil through one collision."""
    for second, right in five_second_axes(selected):
        old_on_second = sum(not side(second, p) for p in old)
        if old_on_second > 1 or (ORIGIN in right and not old_on_second):
            continue
        left_needed = tuple(i for i in retained if needed & (1 << i) and side(second, OLD[i]))
        if len(left_needed) > 1:
            continue
        yield from sparse_first_five(old, retained, selected, second, right, left_needed, counts)


def sparse_first_five(old, retained, selected, second, right, left_needed, counts):
    pivots = left_needed or (*retained, None)
    first_axes = {axis for i in pivots for axis in candidate_axes(selected, i)}
    for first in sorted(first_axes):
        if sum(not side(first, p) for p in old) > 1:
            continue
        loc = locate(selected, first, second)
        if loc is None:
            continue
        counts["covered layouts", 10, 5] += 1
        if allowed(old, *loc):
            yield first, second, *loc
    if left_needed:
        return
    carriers = tuple(LINES[i] for i in selected) + (second,)
    stationary = old + tuple(sorted(right))
    profile = base_line_scores(stationary)
    for collision in collision_points(selected):
        if not side(second, collision):
            continue
        base = tuple(sorted(set(stationary) | {collision}))
        counts["collision pencils", 10, len(right)] += 1
        mobile_carriers = tuple(line for line in carriers if side(line, collision))
        remaining = 7 - len(right) - len(mobile_carriers)
        if not can_meet_fixed_lines_in_pencil(collision, mobile_carriers,
                                              base_line_scores(base)[:24], 3-remaining):
            continue
        for first in pencil_lines(carriers, base, collision):
            if any(not side(first, p) for p in old):
                continue
            loc = locate(selected, first, second)
            if loc is None:
                continue
            points = hits(first, selected)
            if len(points) != 4 and not (len(points) == 3 and collision == ORIGIN):
                continue
            minimum = 3-len(loc[1])
            new = tuple(p for p in loc[0] if p not in right)
            if base_lines_pass(profile, new, minimum) and fixed_lines_pass(old + loc[0], minimum):
                yield first, second, *loc


def check_rich_geometry():
    """Exclude seven transverse lines and the unanchored six-line case."""
    intersections = Counter()
    for i, j in combinations(RICH, 2):
        if (point := meet(LINES[i], LINES[j])) is not None:
            intersections[point] += 1
    assert intersections[ORIGIN] == 3 and len(CENTRAL) == 3
    assert all(m == 1 for p, m in intersections.items() if p != ORIGIN)

    checked = Counter()
    outer = sorted(set(RICH) - set(CENTRAL))
    central_hits = [tuple((j, q) for j in outer if (q := meet(LINES[i], LINES[j])) is not None)
                    for i in CENTRAL]
    for rows in product(*central_hits):
        supports, points = zip(*rows)
        if len(set(supports)) != 3 or len(set(points)) != 3:
            continue
        checked[6] += 1
        line = cross(points[0], points[1])
        assert not side(line, ORIGIN) or side(line, points[2])

    outer_hits = [(frozenset((i, j)), q) for i, j in combinations(outer, 2)
                  if (q := meet(LINES[i], LINES[j])) is not None]
    for (a, p), (b, q) in combinations(outer_hits, 2):
        if a & b or p == q:
            continue
        checked[7] += 1
        assert side(cross(p, q), ORIGIN)
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--minimum-hard", type=int, choices=(10, 12, 14, 16), default=10)
    parser.add_argument("--transversals", type=int, choices=(4, 5, 6))
    args = parser.parse_args()
    print("geometry-only crossing arrangements", sorted(check_rich_geometry().items()), flush=True)
    check_origin_sparse_four_axis()
    counts = Counter()
    survivors = []
    for dead in deletion_orbits():
        hard, rows = deletion_rows(dead)
        size = population(hard)
        if size < args.minimum_hard:
            continue
        old = tuple(p for i, p in enumerate(OLD) if i not in dead)
        retained = tuple(i for i in range(len(OLD)) if i not in dead)
        pairs = {i: cover for i in RICH if i in rows
                 if (cover := union(masks(*rows[i], hard, 2)))}
        assert all(population(m) <= 2 for m in pairs.values())
        counts["deletions", size, 0] += 1
        numbers = {10: (4, 5, 6), 12: (5, 6), 14: (6,), 16: ()}
        for n in numbers[size]:
            if args.transversals is not None and n != args.transversals:
                continue
            # With exactly two required axial pivots, all transversal masks are saturated.
            saturated = size == 2*n + 2
            if saturated:
                choices = combinations((i for i in pairs if population(pairs[i]) == 2), n)
            else:
                choices = combinations(pairs, n)
            for selected in choices:
                left = hard & ~union(pairs[i] for i in selected)
                if population(left) > 2:
                    continue
                counts["transversal covers", size, n] += 1
                if (size, n) == (10, 5):
                    for a, b, fixed, moving in ten_sparse_five(old, retained, selected, left, counts):
                        survivors.append((dead, selected, a, b, fixed, moving))
                    continue
                required = tuple(i for i in range(len(OLD)) if left & (1 << i)) if saturated else ()
                assert not saturated or len(required) == 2
                for a, b, fixed, moving in layouts(selected, required):
                    if any(sum(not side(axis, p) for p in old) > 1 for axis in (a, b)):
                        continue
                    counts["layouts", size, n] += 1
                    # Every uncovered hard pivot must lie on an axis.
                    if any(side(a, p) and side(b, p) for i, p in enumerate(OLD) if left & (1 << i)):
                        continue
                    counts["covered layouts", size, n] += 1
                    if allowed(old, fixed, moving):
                        survivors.append((dead, selected, a, b, fixed, moving))
                if (size, n) == (10, 4):
                    for a, b, fixed, moving in old_pivot_pencils(old, selected, required, counts):
                        survivors.append((dead, selected, a, b, fixed, moving))
    for k, v in sorted(counts.items()):
        print(k, v)
    print("unresolved templates", len(survivors))
    for row in sorted(survivors):
        print("unresolved", row)
    assert not survivors


if __name__ == "__main__":
    main()
