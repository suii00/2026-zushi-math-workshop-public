"""Five collinear new points with a primary line supported by old points."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from audit_low_usefulness import (LINES, OLD, OLD_SET, ON, RICH, bits, cross, meet,
                                  min_balance, population, side)
from seven_general15 import (DELETIONS, compatible_fixed_lines, might_survive, pivot_profile,
                              possible, possible_pivots, samples)


def pencils():
    intersections = {
        p for i, j in combinations(RICH, 2)
        if (p := meet(LINES[i], LINES[j])) is not None
    }
    arms = {p: {i for i in RICH if side(LINES[i], p) == 0} for p in intersections}
    origin, = (p for p, through in arms.items() if len(through) == 3)
    assert origin == (0, 0, 1)
    return origin, arms


def central_hits(origin, arms):
    histogram = Counter()
    for i in RICH:
        if side(LINES[i], origin):
            histogram[sum(meet(LINES[i], LINES[j]) is not None for j in arms[origin])] += 1
    assert histogram == {0: 3, 2: 12}
    return histogram


def five_arms(origin, arms):
    for other in arms.keys() - {origin}:
        through = arms[origin] | arms[other]
        if len(through) != 5:
            continue
        for i in range(len(LINES)):
            if not side(LINES[i], origin) or not side(LINES[i], other):
                continue
            hits = {meet(LINES[i], LINES[j]) for j in through}
            if None not in hits and len(hits) == 5:
                yield i, None, tuple(sorted(through)), tuple(sorted(hits | {origin, other}))


def rich_main_four_arms(arms):
    for left, right in combinations(sorted(arms), 2):
        for b, c in product(combinations(sorted(arms[left]), 2),
                            combinations(sorted(arms[right]), 2)):
            used = set(b+c)
            if len(used) != 4:
                continue
            for i in RICH:
                if not side(LINES[i], left) or not side(LINES[i], right):
                    continue
                hits = {meet(LINES[i], LINES[j]) for j in used}
                if None not in hits:
                    assert len(hits) >= 3
                    yield i, None, tuple(sorted(used)), tuple(sorted(hits | {left, right}))


def rich_main_pair_between_outsiders(origin, arms):
    # The fourth useful two-new line joins the two outsiders. It uses
    # one rich incidence at each, so one outsider must be the origin.
    for other, through in arms.items():
        shared = through & arms[origin]
        if other == origin or not shared:
            continue
        k, = shared
        trans = (arms[origin] - {k}) | (through - {k})
        assert len(trans) == 3
        for i in RICH:
            if not side(LINES[i], origin) or not side(LINES[i], other):
                continue
            if meet(LINES[i], LINES[k]) is not None:
                continue
            hits = {meet(LINES[i], LINES[j]) for j in trans}
            if None not in hits:
                assert len(hits) == 3
                yield i, None, tuple(sorted(trans | {k})), tuple(sorted(hits | {origin, other}))


def rich_main_three_arms(arms):
    # K is short. One off-axis point on K has two rich arms and is thus
    # the only external rich crossing on K. The other has one rich arm.
    for k, special in enumerate(LINES):
        if k in RICH:
            continue
        for off, used in arms.items():
            if side(special, off):
                continue
            assert len(used) == 2
            for j in RICH:
                other = meet(LINES[j], special)
                if j in used or other is None or other == off:
                    continue
                through = used | {j}
                for i in RICH:
                    if not side(LINES[i], off) or not side(LINES[i], other):
                        continue
                    hits = {meet(LINES[i], LINES[l]) for l in through}
                    triple = meet(LINES[i], special)
                    if None not in hits and triple is not None:
                        assert triple not in hits and len(hits) >= 2
                        yield i, k, tuple(sorted(through)), tuple(sorted(hits | {off, other, triple}))


def same_axis_survives(old, points, axis, count):
    if not count:
        return min_balance(old+points) >= 3
    positions = tuple(p for p in samples(axis, OLD+points, count)
                      if p not in OLD_SET and p not in points)
    return any(min_balance(old+points+free) >= 3 for free in combinations(positions, count))


def raw_cross(p, q):
    a, b, c = p
    u, v, w = q
    return b*w-c*v, c*u-a*w, a*v-b*u


def evaluate(line, point):
    return sum(a*b for a, b in zip(line, point))


def at_axis(base, step, arm_lines, value):
    if value is None:  # vertical direction
        axis = step
    else:
        axis = tuple(value.denominator*a + value.numerator*b for a, b in zip(base, step))
    added = tuple(cross(axis, line) for line in arm_lines)
    if None in added or any(not p[2] for p in added) or len(set(added)) != 5:
        return None
    return added


def axis_survivors(old, points, pivot, arms):
    """Necessary constraints for the unique-old-point axis over an exact pencil."""
    x, y, z = pivot
    base, step = (0, z, -y), (-z, 0, x)
    arm_lines = tuple(LINES[i] for i in arms)
    blocked = (set(OLD_SET) - {pivot}) | set(points)
    blocked.update(p for l, m in combinations(arm_lines, 2)
                   if (p := cross(l,m)) is not None and p[2])
    blocked.discard(pivot)
    invalid = {
        Fraction(-evaluate(base, p), slope)
        for p in blocked if (slope := evaluate(step, p))
    }
    eq = tuple(sorted({cross(p, q) for p, q in combinations(old+points, 2)}))
    scores = tuple(sum(side(line,p) for p in old+points) for line in eq)
    cuts = set(invalid)
    for arm in arm_lines:
        first, second = raw_cross(base, arm), raw_cross(step, arm)
        if second[2]:
            cuts.add(Fraction(-first[2], second[2]))
        if (slope := second[0]*z - x*second[2]):
            cuts.add(Fraction(x*first[2] - first[0]*z, slope))
        for line in eq:
            if (slope := evaluate(line, second)):
                cuts.add(Fraction(-evaluate(line, first), slope))
    cuts = sorted(cuts)
    samples = [cuts[0]-1, *cuts, cuts[-1]+1]
    samples.extend((u+v)/2 for u,v in zip(cuts,cuts[1:]))
    if all(evaluate(step, p) for p in blocked):
        samples.append(None)
    for value in samples:
        if value in invalid or (added := at_axis(base, step, arm_lines, value)) is None:
            continue
        # With no other old point on L, 18 points lie off L. To
        # serve its old pivot, all five intersections lie on one ray.
        coordinate = 1 if value is None else 0
        distances = [(p[coordinate]*z - pivot[coordinate]*p[2]) for p in added]
        if min(distances) <= 0 <= max(distances):
            continue
        for line, delta in zip(eq, scores):
            if abs(delta + sum(side(line, p) for p in added)) <= 2:
                break
        else:
            yield value, added


def coinciding_arms(old, outsiders, pivot, arms):
    """At a transverse coincidence, bound the effect of all unfixed points."""
    lines = tuple(LINES[i] for i in arms)
    directions = {
        cross(pivot, point) for l, m in combinations(lines, 2)
        if (point := meet(l, m)) is not None and point not in outsiders
    }
    positions = Counter()
    for axis in directions:
        if any(not side(axis, p) for p in (*outsiders, *(p for p in OLD if p != pivot))):
            continue
        hits = {meet(axis, line) for line in lines}
        if None in hits:
            continue
        free = 5-len(hits)
        assert 0 < free <= 2
        positions["finite"] += 1
        coordinate = 0 if axis[1] else 1
        distances = [p[coordinate]*pivot[2] - pivot[coordinate]*p[2] for p in hits]
        if min(distances) <= 0 <= max(distances):
            continue
        positions["single ray"] += 1
        fixed = tuple(sorted(hits | set(outsiders)))
        assert min_balance(old+fixed) + free <= 2
    return positions


def unsupported(orig, arms):
    choices = [(other, tuple(sorted(arms[orig] | through))) for other, through in arms.items()
               if len(arms[orig] | through) == 5]
    seen = set()
    tested = 0
    passed = 0
    collisions = Counter()
    for dead in DELETIONS:
        hard, pair, _ = pivot_profile(dead)
        if population(hard) != 11:
            continue
        old = tuple(p for i, p in enumerate(OLD) if i not in dead)
        for other, chosen in choices:
            left = hard
            for i in chosen:
                left &= ~pair.get(i, 0)
            if population(left) != 1:
                continue
            pivot = OLD[left.bit_length()-1]
            if any(not side(LINES[i], pivot) for i in chosen):
                continue
            tested += 1
            seen.add((pivot, other))
            collisions.update(coinciding_arms(old, (orig, other), pivot, chosen))
            for value, added in axis_survivors(old, (orig, other), pivot, chosen):
                passed += 1
                print("unsupported-axis fixed-line survivor", dead, pivot, other, value, added, flush=True)
    print("unsupported-axis pencils by (pivot, other off point)", len(seen))
    print("unsupported-axis (deletion, pencil) combinations", tested)
    print("unsupported-axis samples passing fixed lines", passed)
    print("unsupported-axis coinciding-arm directions", sorted(collisions.items()))
    print("unsupported-axis coinciding-arm directions passing the fixed-line bound", 0)
    assert not passed


def main():
    origin, arms = pencils()
    print("noncentral rich lines by number of fresh intersections with central rich lines",
          sorted(central_hits(origin, arms).items()), flush=True)
    five = set(five_arms(origin, arms))
    four = set(rich_main_four_arms(arms))
    two_new_between = set(rich_main_pair_between_outsiders(origin, arms))
    three = set(rich_main_three_arms(arms))
    print("old-supported templates: five arms, four arms, three arms and two-new K, three arms and triple K",
          len(five), len(four), len(two_new_between), len(three), flush=True)
    assert all(i not in RICH for i, _, _, _ in five)
    options = five | four | two_new_between | three
    counts, preliminary, joint, full = (Counter() for _ in range(4))
    for dead in DELETIONS:
        hard, pair, active = pivot_profile(dead)
        size = population(hard)
        counts[size] += 1
        if size != 11:
            continue
        old = tuple(p for i, p in enumerate(OLD) if i not in dead)
        scores = dict(active)
        extra = {}
        for i, delta in active:
            on = [j for j in ON[i] if j not in dead]
            extra[i] = tuple(hard & bits(on[k] for k in possible(len(on), delta, r)) for r in (3, 5))
        for axis, special, trans, points in options:
            if any(i not in pair for i in trans):
                continue
            primary = extra[axis][1] if axis in extra else hard & bits(ON[axis])
            if special is None:
                triple = 0
            elif special not in extra or not (triple := extra[special][0]):
                continue
            covered = primary | triple
            for i in trans:
                covered |= pair[i]
            if hard & ~covered:
                continue
            free = (axis,) * (7-len(points))
            if axis in extra:
                primary = possible_pivots(old, points, free, axis, primary, scores[axis])
            if special is not None:
                triple = possible_pivots(old, points, free, special, triple, scores[special])
            covered = primary | triple
            for i in trans:
                covered |= possible_pivots(old, points, free, i, pair[i], scores[i])
            if hard & ~covered or not might_survive(old, points, free, active, False):
                continue
            key = (len(trans), len(free))
            preliminary[key] += 1
            supports = (axis, *trans) if special is None else (axis, special, *trans)
            if compatible_fixed_lines(old, points, free, supports, False):
                joint[key] += 1
                if same_axis_survives(old, points, axis, len(free)):
                    full[key] += 1
                    print("survivor", dead, axis, special, trans, points, flush=True)
    print("deletions by hard pivots", sorted(counts.items()))
    print("passing pivot and fixed-line bounds", sorted(preliminary.items()))
    print("passing joint signs on determined fixed lines", sorted(joint.items()))
    print("passing exact co-linear moving-point arrangement", sorted(full.items()))
    assert not full
    unsupported(origin, arms)


if __name__ == "__main__":
    main()
