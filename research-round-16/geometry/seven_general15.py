"""General-position replacement of four old points by seven new points."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import lcm

from audit_low_usefulness import (BASE, LINES, OLD, OLD_SET, OLD_SIGNS, ON, RICH,
                                  bits, cross, fixed_signs, meet, min_balance,
                                  passes_old, population, side)

DELETIONS = tuple(combinations(range(21), 4))


@cache
def possible(n, imbalance, new):
    return tuple(j for j in range(n) if any(
        abs(2*(j+before) - (n+new-1)) > abs(imbalance+2*positive-(7-new)) >= 3
        for before in range(new+1) for positive in range(8-new)
    ))


def pivot_profile(deleted):
    kept = ((1 << 21) - 1) ^ bits(deleted)
    hard = kept
    active = []
    possible_pairs = {}
    for i, base in enumerate(BASE):
        order = [j for j in ON[i] if kept & (1 << j)]
        if len(order) <= 1:
            continue
        score = base - sum(OLD_SIGNS[j][i] for j in deleted)
        active.append((i, score))
        for new in (0, 1):
            hard &= ~bits(order[k] for k in possible(len(order), score, new))
        potential = bits(order[k] for k in possible(len(order), score, 2))
        if potential:
            possible_pairs[i] = potential
    pairs = {i: hard & cover for i, cover in possible_pairs.items() if hard & cover}
    assert all(i in RICH and population(cover) <= 2 for i, cover in pairs.items())
    return hard, pairs, active


def covers(hard, pairs, number):
    if len(pairs) < number:
        return
    for selected in combinations(pairs, number):
        uncovered = hard
        for i in selected:
            uncovered &= ~pairs[i]
        if not uncovered:
            yield selected


@cache
def intersections(supports, extra_line=None):
    equations = tuple(LINES[i] for i in supports)
    if extra_line is not None:
        equations += (extra_line,)
    hit = {}
    for i, j in combinations(range(len(equations)), 2):
        p = meet(equations[i], equations[j])
        if p is not None:
            hit[p] = hit.get(p, 0) | (1 << i) | (1 << j)
    return tuple(sorted(hit.items(), key=lambda item: (-population(item[1]), item[0])))


@cache
def placements(supports, need_counts=None, required=(), extra_line=None):
    labels = supports + ((-1,) if extra_line is not None else ())
    counts = need_counts if need_counts is not None else (2,) * len(labels)
    points = intersections(supports, extra_line)
    if required:
        seen = dict(points)
        if any(p not in seen for p in required):
            return ()
        counts = tuple(count-sum(bool(seen[p] & (1 << i)) for p in required)
                       for i, count in enumerate(counts))
        if min(counts) < 0:
            return ()
    vertices = tuple((p,mask) for p,mask in points if p not in required)
    # Sort intersections by degree. A point elsewhere supplies at
    # most one incidence to the selected supports.
    extras = [population(mask) - 1 for p, mask in vertices]
    out = []

    def visit(start, fixed, need):
        free = 7 - len(fixed)
        deficit = sum(need)
        if deficit <= free:
            if len(supports) == 7 and need_counts is None:
                assert free <= 1 and deficit == free
            moving = tuple(support for support, n in zip(labels, need) for _ in range(n))
            moving += (None,) * (free - deficit)
            out.append((tuple(sorted(fixed)), moving))
        if not free or deficit > free + sum(extras[start:start+free]):
            return
        saturated = bits(i for i, n in enumerate(need) if n == 0)
        for j in range(start, len(vertices)):
            p, mask = vertices[j]
            if mask & saturated:
                continue
            demand = tuple(n - bool(mask & (1 << i)) for i, n in enumerate(need))
            visit(j+1, fixed+(p,), demand)

    visit(0, required, counts)
    return tuple(out)


def general_position(points):
    return all(side(cross(a, b), c) != 0 for a, b, c in combinations(points, 3))


def samples(line_index, points, per_interval=1):
    """Every cut and interval made by the lines through the fixed points."""
    yield from samples_on_line(LINES[line_index], points, per_interval)


def samples_on_line(line, points, per_interval=1):
    a, b, c = line
    px, py = (Fraction(-c, a), Fraction(0)) if a else (Fraction(0), Fraction(-c, b))
    cuts = set()
    for first, second in combinations(points, 2):
        u, v, w = cross(first, second)
        slope = u*b-v*a
        if slope:
            cuts.add(-(u*px+v*py+w)/slope)
    ordered = sorted(cuts)
    t_values = list(ordered)
    t_values.extend(ordered[0]-j for j in range(1, per_interval+1))
    t_values.extend(ordered[-1]+j for j in range(1, per_interval+1))
    t_values.extend(u + (v-u)*j/(per_interval+1)
                    for u, v in zip(ordered, ordered[1:]) for j in range(1, per_interval+1))
    for t in t_values:
        x, y = px+b*t, py-a*t
        z = lcm(x.denominator, y.denominator)
        yield (int(x*z), int(y*z), z)


def one_point_survives(old, fixed, moving, require_general_position=True):
    points = old + fixed
    if min_balance(points) + int(moving is not None) <= 2:
        return False
    if moving is None:
        return True
    # Cut at every point where an orientation involving the moving point
    # changes. A collision is also a cut, since the fixed points span a plane.
    for p in samples(moving, OLD + fixed):
        if p in OLD_SET or p in fixed:
            continue
        if require_general_position and not general_position(fixed + (p,)):
            continue
        if min_balance(points + (p,)) >= 3:
            return True
    return False


@cache
def flexible_contribution(line, support):
    if support is None:
        return 0, 1
    a, b, c = LINES[support]
    u, v, _ = line
    if u*b != v*a:
        return 0, 1
    point = (-c, 0, a) if a else (0, -c, b)
    if point[2] < 0:
        point = tuple(-x for x in point)
    return side(line, point), 0


def can_reach_three(line, score, moving):
    adjustments = [flexible_contribution(line, support) for support in moving]
    return abs(score + sum(constant for constant, _ in adjustments)) + sum(
        free for _, free in adjustments
    ) >= 3


def possible_pivots(old, fixed, moving, support, candidates, score):
    """Necessary pivot set when all new points on this support are accounted for."""
    line = LINES[support]
    a, b, _ = line
    on_line = tuple(p for p in old + fixed if not side(line, p))
    off_score = score + sum(side(line, p) for p in fixed)
    other_moves = [flexible_contribution(line, m) for m in moving if m != support]
    count_off = sum(can_change for _, can_change in other_moves)
    off_score += sum(constant for constant, _ in other_moves)
    floor = min((abs(off_score + 2*j - count_off)
                 for j in range(count_off + 1)
                 if abs(off_score + 2*j - count_off) >= 3), default=24)
    count_on = moving.count(support)
    possible = 0
    for i, (x, y, z) in enumerate(OLD):
        if not candidates & (1 << i):
            continue
        old_ray = 0
        for u, v, w in on_line:
            jump = b*(u*z - x*w) - a*(v*z - y*w)
            old_ray += (jump > 0) - (jump < 0)
        if abs(old_ray) + count_on > floor:
            possible |= 1 << i
    return possible


def might_survive(old, fixed, moving, active, require_general_position):
    if not moving:
        return passes_old(fixed, None, active) and one_point_survives(old, fixed, None)
    shifts = fixed_signs(fixed)
    if any(not can_reach_three(LINES[i], delta + shifts[i], moving) for i, delta in active):
        return False
    if len(moving) == 1 and moving[0] is not None:
        return passes_old(fixed, moving[0], active) and one_point_survives(
            old, fixed, moving[0], require_general_position)
    full = old + fixed
    return all(can_reach_three(line, sum(side(line, p) for p in full), moving)
               for line in {cross(p, q) for p, q in combinations(full, 2)})


@cache
def lawful_samples(axis, fixed, selected, require_general_position):
    blockers = [LINES[i] for i in selected if i != axis]
    new_lines = [cross(p, q) for p, q in combinations(fixed, 2)] if require_general_position else []
    return tuple(p for p in samples(axis, OLD + fixed)
                 if p not in OLD_SET and p not in fixed
                 and all(side(line, p) for line in (*blockers, *new_lines)))


def compatible_fixed_lines(old, fixed, moving, supports, require_general_position):
    """Joint signs on all lines through two fixed points for two or three movers."""
    if len(moving) not in (2, 3) or None in moving:
        return True
    full = old + fixed
    equations = tuple(sorted({cross(p, q) for p, q in combinations(full, 2)}))
    rows = [(line, score) for line in equations
            if abs(score := sum(side(line, p) for p in full)) < 3+len(moving)]
    vectors = sorted((sorted({tuple(side(line, p) for line, _ in rows)
                              for p in lawful_samples(axis, fixed, supports, require_general_position)})
                      for axis in moving), key=len)
    if not all(vectors):
        return False
    last = vectors[-1]
    earlier = vectors[:-1]
    limit = len(earlier)
    total = (1 << len(last)) - 1
    masks = []
    for i, (_, delta) in enumerate(rows):
        allowed = tuple(bits(j for j, vec in enumerate(last) if abs(delta + a + vec[i]) >= 3)
                        for a in range(-limit, limit+1))
        masks.append((i, allowed))
    masks.sort(key=lambda item: sum(population(m) for m in item[1]))
    for prefix in product(*earlier):
        possible = total
        for i, allowed in masks:
            shift = prefix[0][i] if limit == 1 else prefix[0][i] + prefix[1][i]
            possible &= allowed[limit + shift]
            if not possible:
                break
        if possible:
            return True
    return False


def higher_capacity():
    counts = Counter()
    for dead in DELETIONS:
        hard, _, active = pivot_profile(dead)
        maxima = [0] * 6
        for i, score in active:
            order = [j for j in ON[i] if j not in dead]
            for r in range(2, 8):
                covered = bits(order[k] for k in possible(len(order), score, r)) & hard
                maxima[r-2] = max(maxima[r-2], population(covered))
        assert all(value <= bound for value, bound in zip(maxima, (2, 2, 3, 3, 3, 3)))
        counts[population(hard), tuple(maxima)] += 1
    assert sum(counts.values()) == 5985
    print("deletions by hard pivots and capacities for two through seven new points", sorted(counts.items()))
    print("maximum capacities for two through seven new points", (2, 2, 3, 3, 3, 3))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--supports", type=int, choices=(6, 7), default=7)
    parser.add_argument("--allow-incidental-collinearity", action="store_true",
                        help="test the two-new support lines without imposing general position")
    parser.add_argument("--capacity", action="store_true",
                        help="verify the hard-pivot capacities alone")
    args = parser.parse_args()
    if args.capacity:
        higher_capacity()
        return
    number = args.supports
    general = not args.allow_incidental_collinearity
    hist, support_counts, shape_counts, past_old, survivors = (Counter() for _ in range(5))
    unresolved = set()
    past_bounds = Counter()
    for dead in DELETIONS:
        hard, pair, active = pivot_profile(dead)
        size = population(hard)
        hist[size] += 1
        if size > 2*number:
            continue
        old = tuple(p for i, p in enumerate(OLD) if i not in dead)
        scores = dict(active)
        for support in covers(hard, pair, number):
            support_counts[size] += 1
            for fixed, free in placements(support):
                if general and not general_position(fixed):
                    continue
                shape_counts[size, len(free)] += 1
                if number == 6:
                    uncovered = hard
                    for i in support:
                        uncovered &= ~possible_pivots(old, fixed, free, i, pair[i], scores[i])
                    if uncovered:
                        continue
                    if might_survive(old, fixed, free, active, general):
                        past_bounds[size, len(free)] += 1
                        if compatible_fixed_lines(old, fixed, free, support, general):
                            survivors[size, len(free)] += 1
                            unresolved.add(dead)
                else:
                    moving = free[0] if free else None
                    if passes_old(fixed, moving, active):
                        past_old[size, len(free)] += 1
                        if one_point_survives(old, fixed, moving, general):
                            survivors[size, len(free)] += 1
                            print("surviving case", dead, support, fixed, moving)
    print("deletions by hard-pivot count", sorted(hist.items()))
    print("selected support lines", number)
    print("require general position", general)
    print("covering choices by hard-pivot count", sorted(support_counts.items()))
    print("placements by hard-pivot count and movable points", sorted(shape_counts.items()))
    assert hist == {11: 2673, 13: 2574, 15: 693, 17: 45}
    if number == 7:
        print("placements passing old lines", sorted(past_old.items()))
        print("placements passing all determined lines", sorted(survivors.items()))
        assert not survivors
    else:
        print("placements passing pivot bounds, separate fixed-line checks and one-dimensional checks",
              sorted(past_bounds.items()))
        print("placements passing joint sign constraints on fixed lines", sorted(survivors.items()))
        print("deletions not eliminated in six-support case", len(unresolved))
        assert not survivors


if __name__ == "__main__":
    main()
