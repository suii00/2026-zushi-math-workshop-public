"""Cases with four collinear additions and nineteen retained old points."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations

from audit_low_usefulness import (BASE, LINES, OLD, OLD_SET, OLD_SIGNS, ON, RICH,
                                  bits, cross, meet, population, side, signs)
from collinear_insert15 import imbalance, insert
from collinear_nineteen15 import deletion_orbits, pivot_profile, smallest_off
from line_parameter_sweep15 import can_meet_fixed_lines_in_pencil
from seven_general15 import samples_on_line
from sixteen_five_four_sparse15 import base_line_scores, fixed_lines_pass, pencil_lines
from twenty_general15 import incidence


def axis_options(order, hard, score, fresh):
    total = len(order)+fresh
    tails = {i for i in range(total) if abs(2*i+1-total) > score}
    for occupied in combinations(range(total), fresh):
        kept = (i for i in range(total) if i not in occupied)
        yield bits(p for p, j in zip(order, kept) if hard & (1 << p) and j in tails), len(tails.intersection(occupied))


def check_capacity(rows, hard):
    for i, (order, score) in rows.items():
        for new in (1, 2, 4):
            bound = smallest_off(score, new)
            cap = max(population(m)+v for m, v in axis_options(order, hard, bound, new))
            if new == 1:
                assert cap <= 2
            elif new == 2:
                assert cap <= (3 if len(order) >= 4 else 2)
            else:
                assert cap <= (5 if i in RICH else 4)


@cache
def location(point):
    x, y, z = point
    return Fraction(x, z), Fraction(y, z)


def located_mask(order, hard, fresh, score, remaining):
    count = len(order)+len(fresh)
    floor = min((abs(score+2*j-remaining) for j in range(remaining+1)
                 if abs(score+2*j-remaining) >= 2), default=24)
    ranks = tuple(sorted(map(location, fresh)))
    return bits(p for i, p in enumerate(order) if hard & (1 << p)
                and abs(2*(i+sum(t < location(OLD[p]) for t in ranks))+1-count) > floor)


def union(masks):
    cover = 0
    for m in masks:
        cover |= m
    return cover


def place(forced, options, budget):
    by_pivot = {i: tuple((q, m) for q, m in options.items() if m & (1 << i))
                for i in range(len(OLD)) if forced & (1 << i)}

    def visit(todo, chosen):
        if not todo:
            yield chosen
        elif len(chosen) < budget:
            i = min((i for i in by_pivot if todo & (1 << i)), key=lambda i: len(by_pivot[i]))
            for q, m in by_pivot[i]:
                yield from visit(todo & ~m, chosen | {q})

    yield from visit(forced, frozenset())


@cache
def axial_hits(axis, arms):
    return tuple((i, q) for i in arms if (q := meet(axis, LINES[i])) is not None)


def test_fixed_axis(axis, outside, rich, thin, old, rows, axial_row, hard, counts):
    above = side(axis, outside)
    if not above:
        return
    ordering, score = axial_row
    score += above
    if abs(score) < 2:
        return
    active = rich | thin
    axial = tuple({m for m, _ in axis_options(ordering, hard, abs(score), 4)})
    direct = union(located_mask(rows[i][0], hard, (outside,), rows[i][1], 4)
                   for i in rich)
    options = {}
    for i, q in axial_hits(axis, tuple(sorted(set(RICH) | active))):
        order, delta = rows[i]
        fresh = (outside, q) if i in active else (q,)
        cover = located_mask(order, hard, fresh, delta+side(LINES[i], outside), 3)
        if cover:
            options[q] = options.get(q, 0) | cover
    legitimate = union(options.values()) | direct
    chosen = set()
    for mask in axial:
        pending = hard & ~mask
        if pending & ~legitimate:
            continue
        for fixed in place(pending & ~direct, options, 4):
            if fixed in chosen:
                continue
            chosen.add(fixed)
            moving = 4-len(fixed)
            base = old + (outside,) + tuple(sorted(fixed))
            counts["hard-pivot layouts", moving] += 1
            if moving:
                witness = insert(base, axis, moving, 2)
                assert witness is None, (old, axis, fixed, outside, witness)
            else:
                assert imbalance(base) <= 1, (old, axis, fixed, outside)


def free_exterior_shapes(points, rich, thin):
    origin = (0, 0, 1)
    hubs = {p for p, r in zip(points, rich) if len(r) >= 2}
    thin_hubs = Counter(i for p, arms in zip(points, thin) if p in hubs for i in arms)
    assert all(n == 1 for n in thin_hubs.values())
    assert all(side(line, origin) or i in RICH for i, line in enumerate(LINES))
    rich_axes = {LINES[i] for i in RICH}
    carrier_lines = {cross(origin, q) for q in hubs if q != origin} - rich_axes
    for axis in sorted(carrier_lines):
        hits = defaultdict(set)
        for i in RICH:
            if (q := meet(axis, LINES[i])) is not None:
                hits[q].add(i)
        assert len(hits[origin]) == 3
        spokes = {q: frozenset(i for i, line in enumerate(LINES) if i not in RICH and not side(line, q))
                  for q in hits}
        ordinary = tuple(sorted(q for q, arms in hits.items() if len(arms) == 1))
        for q, arms in hits.items():
            if len(arms) != 2:
                continue
            for a, b in combinations(ordinary, 2):
                fixed = (origin, q, a, b)
                shared = set().union(*(hits[p] for p in fixed))
                if len(shared) != 7:
                    continue
                rich_choices = frozenset(RICH) - shared
                thin_choices = frozenset().union(*(spokes[p] for p in fixed))
                shifts = tuple(map(sum, zip(*(signs(p) for p in fixed))))
                yield axis, fixed, rich_choices, thin_choices, shifts


def last_point_interval(carrier, constraints):
    a, b, c = carrier
    anchor = (-c, 0, a) if a else (0, -c, b)
    if anchor[2] < 0:
        anchor = tuple(-x for x in anchor)
    lower = upper = None
    lower_open = upper_open = False
    for (u, v, w), score in constraints:
        positive = 1 if score > 0 else -1
        slope = positive*(u*b-v*a)
        initial = positive*(u*anchor[0]+v*anchor[1]+w*anchor[2])
        strict = abs(score) == 1
        if not slope:
            if initial < 0 or (strict and initial == 0):
                return False
            continue
        cut = Fraction(-initial, slope)
        if slope > 0 and (lower is None or cut >= lower):
            lower_open = strict or (cut == lower and lower_open)
            lower = cut
        elif slope < 0 and (upper is None or cut <= upper):
            upper_open = strict or (cut == upper and upper_open)
            upper = cut
        if lower is not None and upper is not None:
            if lower > upper or (lower == upper and (lower_open or upper_open)):
                return False
    return True


def test_free_exterior(shapes, old, rows, hard, counts):
    if population(hard) != 13:
        return
    determined = tuple((i, delta) for i, (order, delta) in rows.items() if len(order) >= 2)
    for axis, fresh, rich, thin, shifts in shapes:
        if any(delta+shifts[i] == 0 for i, delta in determined):
            continue
        carriers = tuple(i for i in rich if len(rows[i][0]) >= 3) + tuple(i for i in thin if len(rows[i][0]) == 2)
        restricted = [(LINES[i], delta+shifts[i]) for i, delta in determined if abs(delta+shifts[i]) <= 2]
        feasible = tuple(i for i in carriers if last_point_interval(LINES[i], restricted))
        if not feasible:
            continue
        base = old + fresh
        counts["free-exterior fixed configurations", 0] += 1
        seen = {LINES[i] for i, _ in determined}
        extra = {cross(p, q) for p in fresh for q in base if p != q} - seen
        shifts_extra = tuple((line, sum(side(line, p) for p in base)) for line in extra)
        if any(score == 0 for _, score in shifts_extra):
            continue
        restricted.extend((line, delta) for line, delta in shifts_extra if abs(delta) <= 2)
        for i in feasible:
            line = LINES[i]
            if not last_point_interval(line, restricted):
                continue
            counts["free-exterior supporting lines", 0] += 1
            if insert(base, line, 1, 2) is None:
                continue
            for p in samples_on_line(line, OLD + fresh):
                if p in OLD_SET or p in fresh or not side(axis, p):
                    continue
                if sum(not side(LINES[j], p) for j in RICH) >= 2:
                    continue
                assert imbalance(base + (p,)) <= 1, (old, fresh, p, axis)


def finite_hub_exterior(points, rich, thin):
    old_axes = set(LINES)
    ordinary_hubs = tuple((p, r, t) for p, r, t in zip(points, rich, thin) if len(r) == 2)
    axial_hubs = tuple((p, r) for p, r in zip(points, rich) if len(r) >= 2)
    ground = {p: r for p, r in zip(points, rich) if len(r) == 1}
    for e, e_rich, e_thin in ordinary_hubs:
        if not e_thin:
            continue
        assert len(e_thin) == 1
        arm = LINES[next(iter(e_thin))]
        roots = {(q, a) for a in RICH if (q := meet(arm, LINES[a])) in ground}
        for p, p_rich in axial_hubs:
            if e == p or (len(p_rich) == 2 and e_rich & p_rich):
                continue
            for q, a in roots:
                if a in e_rich or a in p_rich:
                    continue
                axis = cross(p, q)
                if axis is not None and axis not in old_axes and side(axis, e):
                    yield axis, e, e_rich, e_thin


def possible_old_masks(rows, hard):
    return {(i, new): union(m for m, _ in axis_options(order, hard, smallest_off(score, new), new))
            for i, (order, score) in rows.items() for new in (1, 2)}


def test_origin_pencils(exterior, old, rows, hard, counts):
    origin = (0, 0, 1)
    central = frozenset(i for i in RICH if not side(LINES[i], origin))
    other = tuple(i for i in RICH if i not in central)
    old_masks = possible_old_masks(rows, hard)
    allowed_masks = {i: old_masks[i, 1] | old_masks[i, 2] for i in range(len(LINES))}
    rich_axes = {LINES[i] for i in RICH}
    for e, e_rich, e_thin in exterior:
        if len(e_rich) != 2:
            continue
        if population(hard) == 15 and not e_thin:
            continue
        base = old + (origin, e)
        covered = union(allowed_masks[i] for i in central | e_rich | e_thin)
        need = hard & ~covered
        cases = list(combinations(other, 3))
        if e_thin and population(hard) == 13:
            arm = next(iter(e_thin))
            cases.extend((*pair, arm) for pair in combinations(other, 2))
        for chosen in cases:
            pending = need & ~union(allowed_masks[i] for i in chosen)
            if population(pending) > 1:
                continue
            carriers = tuple(LINES[i] for i in chosen)
            counts["origin pencil supports", population(hard)] += 1
            if pending:
                candidates = (cross(origin, OLD[pending.bit_length()-1]),)
            else:
                if not can_meet_fixed_lines_in_pencil(origin, carriers, base_line_scores(base)[:24], 2):
                    continue
                candidates = pencil_lines(carriers, base, origin)
            for axis in candidates:
                if axis in rich_axes or not side(axis, e):
                    continue
                if sum(not side(axis, p) for p in old) > 1:
                    continue
                locations = tuple(meet(axis, line) for line in carriers)
                if None in locations or len(set(locations)) != 3 or e in locations or origin in locations:
                    continue
                if any(sum(not side(LINES[i], p) for i in RICH) > 1 for p in locations):
                    continue
                counts["origin pencil layouts", population(hard)] += 1
                assert not fixed_lines_pass(base + locations, 2), (old, e, axis, locations)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hub-exterior-original-axis", action="store_true",
                        help="test a rich-line intersection exterior and an original nonrich axis")
    parser.add_argument("--hub-exterior-sparse-axis", action="store_true",
                        help="test a rich-line intersection exterior and a nonoriginal sparse axis")
    parser.add_argument("--all-original", action="store_true", help="retain all 21 original points")
    args = parser.parse_args()
    points, rich, thin = incidence()
    assert tuple(sorted(OLD, key=location)) == OLD
    assert all(len(t) <= 3 for t in thin)
    assert all(len(t) <= 1 for r, t in zip(rich, thin) if len(r) >= 2)
    assert all(n == 1 for n in Counter(i for r, ts in zip(rich, thin) if len(r) >= 2 for i in ts).values())
    assert all(side(line, (0, 0, 1)) or i in RICH for i, line in enumerate(LINES))
    if args.hub_exterior_original_axis or args.hub_exterior_sparse_axis:
        outside = tuple((p, r, t) for p, r, t in zip(points, rich, thin) if len(r) >= 2)
        assert len(outside) == 76
        axes = () if args.hub_exterior_sparse_axis else tuple(i for i in range(len(LINES)) if i not in RICH)
    else:
        outside = tuple((p, r, t) for p, r, t in zip(points, rich, thin) if len(r) == 1 and len(t) >= 2)
        assert len(outside) == 45
        axes = RICH
    free_shapes = () if (args.hub_exterior_original_axis or args.hub_exterior_sparse_axis) else tuple(free_exterior_shapes(points, rich, thin))
    sparse = tuple(sorted(set(finite_hub_exterior(points, rich, thin)))) if args.hub_exterior_sparse_axis else ()
    print("shapes with one original secant through the exterior point", len(free_shapes), flush=True)
    if args.hub_exterior_sparse_axis:
        print("nonoriginal carriers with ordinary axial and exterior hubs", len(sparse), flush=True)
    counts = Counter()
    for dead in ([()] if args.all_original else deletion_orbits()):
        old = tuple(p for i, p in enumerate(OLD) if i not in dead)
        hard, _ = pivot_profile(dead)
        rows = {i: (tuple(p for p in indices if p not in dead), BASE[i]-sum(OLD_SIGNS[j][i] for j in dead))
                for i, indices in enumerate(ON)}
        check_capacity(rows, hard)
        counts["deletion representatives", population(hard)] += 1
        for a in axes:
            for p, r, t in outside:
                test_fixed_axis(LINES[a], p, r, t, old, rows, rows[a], hard, counts)
        test_free_exterior(free_shapes, old, rows, hard, counts)
        if args.hub_exterior_sparse_axis:
            if population(hard) == 13:
                for axis, p, r, t in sparse:
                    on = tuple(i for i, q in enumerate(OLD) if i not in dead and not side(axis, q))
                    assert len(on) <= 1
                    score = sum(side(axis, q) for q in old)
                    test_fixed_axis(axis, p, r, t, old, rows, (on, score), hard, counts)
            test_origin_pencils(outside, old, rows, hard, counts)
    print("exterior candidates, contingent on at most two rich hubs", len(outside))
    print(sorted(counts.items()))
    print("successful configurations 0")


if __name__ == "__main__":
    main()
