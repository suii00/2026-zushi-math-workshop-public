"""Two axes through published points, with four plus four or three new points."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

from audit_low_usefulness import (BASE, LINES, OLD, OLD_SIGNS, ON, RICH, bits, cross,
                                  meet, min_balance, passes_old, population, side)
from seven_general15 import (DELETIONS, compatible_fixed_lines, might_survive,
                              pivot_profile, possible, possible_pivots)


def arrangements(axes, number, secondary):
    for left, right in axes:
        join = meet(LINES[left], LINES[right]) if secondary == 4 else None
        if secondary == 4 and join is None:
            continue
        hits = {}
        for i in RICH:
            if i in (left, right):
                continue
            p, q = meet(LINES[left], LINES[i]), meet(LINES[right], LINES[i])
            if p is not None and q is not None and p != q and join not in (p, q):
                hits[i] = p, q
        for selected in combinations(hits, number):
            first = {hits[i][0] for i in selected}
            second = {hits[i][1] for i in selected}
            exclusive_right = 3
            exclusive_left = 3 if secondary == 4 else 4
            if len(first) > exclusive_left or len(second) > exclusive_right:
                continue
            assert min(len(first), len(second)) >= 2
            fixed = tuple(sorted(first | second | ({join} if join is not None else set())))
            moving = (left,)*(exclusive_left-len(first)) + (right,)*(exclusive_right-len(second))
            assert len(fixed)+len(moving) == 7
            yield (left, right), selected, fixed, moving


def pair_partitions(indices):
    if not indices:
        yield ()
        return
    for other in indices[1:]:
        rest = tuple(i for i in indices[1:] if i != other)
        for tail in pair_partitions(rest):
            yield ((indices[0], other), *tail)


def unsupported_sides(chosen, central):
    for partition in pair_partitions(chosen):
        pts = tuple(meet(LINES[i], LINES[j]) for i, j in partition)
        if None in pts or len(set(pts)) != 3:
            continue
        axis = cross(pts[0], pts[1])
        if not side(axis, pts[2]):
            yield axis, pts
    if not central <= set(chosen):
        return
    remaining = sorted(set(chosen) - central)
    origin = (0, 0, 1)
    for left, right in combinations(remaining, 2):
        anchor = meet(LINES[left], LINES[right])
        if anchor is None or anchor == origin:
            continue
        axis = cross(origin, anchor)
        singleton, = set(remaining) - {left, right}
        point = meet(axis, LINES[singleton])
        if point is not None and point not in (origin, anchor):
            yield axis, (origin, anchor, point)


def two_unsupported_six():
    central = {i for i in RICH if not side(LINES[i], (0, 0, 1))}
    old_axes = frozenset(LINES)
    examples = {}
    for chosen in combinations(RICH, 6):
        options = set((axis, tuple(sorted(p))) for axis, p in unsupported_sides(chosen, central)
                      if axis not in old_axes)
        for (left, roots), (right, shoots) in combinations(sorted(options), 2):
            join = meet(left, right)
            if join is None:
                continue
            points = tuple(sorted(set(roots) | set(shoots) | {join}))
            if len(points) != 7:
                continue
            examples[points, chosen] = (left, right)
    print("two unsupported axes with six selected transversals", len(examples))
    cover_count = 0
    for dead in DELETIONS:
        hard, pair, active = pivot_profile(dead)
        if population(hard) > 14:
            continue
        for (points, chosen), (left, right) in examples.items():
            covered = bits(i for i,p in enumerate(OLD) if not side(left,p) or not side(right,p))
            for j in chosen:
                covered |= pair.get(j, 0)
            if hard & ~covered:
                continue
            cover_count += 1
            if passes_old(points, None, active):
                old = tuple(p for i, p in enumerate(OLD) if i not in dead)
                assert min_balance(old+points) <= 2
    print("deletion/template pairs with necessary pivot coverage", cover_count)
    print("surviving pairs", 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--secondary", type=int, choices=(3, 4), default=4)
    parser.add_argument("--unsupported-six", action="store_true")
    args = parser.parse_args()
    if args.unsupported_six:
        two_unsupported_six()
        return
    secondary = args.secondary
    axis_pairs = combinations(range(len(LINES)), 2) if secondary == 4 else permutations(range(len(LINES)), 2)
    four_shapes = tuple(arrangements(axis_pairs, 4, secondary))
    print("new points on the two axes", 4, secondary)
    print("geometric templates with four transversals", len(four_shapes), flush=True)
    covers, prelim, joint = (Counter() for _ in range(3))
    unresolved = set()
    by_axes = defaultdict(list)

    def check(context, shape):
        dead, hard, pair, active, scores, four, other = context
        axes, selected, fixed, moving = shape
        if any(i not in pair for i in selected):
            return
        left = hard & ~four[axes[0]] & ~other[axes[1]]
        for i in selected:
            left &= ~pair[i]
        if left:
            return
        key = population(hard), len(selected), len(moving)
        covers[key] += 1
        old = tuple(p for i, p in enumerate(OLD) if i not in dead)
        left |= possible_pivots(old, fixed, moving, axes[0], four[axes[0]], scores[axes[0]])
        left |= possible_pivots(old, fixed, moving, axes[1], other[axes[1]], scores[axes[1]])
        for i in selected:
            left |= possible_pivots(old, fixed, moving, i, pair[i], scores[i])
        if hard & ~left or not might_survive(old, fixed, moving, active, False):
            return
        prelim[key] += 1
        if compatible_fixed_lines(old, fixed, moving, axes+selected, False):
            joint[key] += 1
            unresolved.add(dead)
            print("unresolved", dead, axes, selected, fixed, moving, flush=True)

    for dead in DELETIONS:
        hard, pair, active = pivot_profile(dead)
        count = population(hard)
        if count > 14:
            continue
        scores = tuple(base - sum(OLD_SIGNS[j][i] for j in dead) for i, base in enumerate(BASE))
        four, other = [], []
        for i, score in enumerate(scores):
            ids = tuple(j for j in ON[i] if j not in dead)
            four.append(hard & bits(ids[k] for k in possible(len(ids), score, 4)))
            other.append(hard & bits(ids[k] for k in possible(len(ids), score, secondary)))
        context = dead, hard, pair, active, scores, four, other
        for shape in four_shapes:
            check(context, shape)
        if count > 12:
            continue
        eligible_four = [l for l, mask in enumerate(four) if population(mask) >= 2]
        eligible_other = [l for l, mask in enumerate(other) if population(mask) >= 2]
        axis_pairs = combinations(eligible_four, 2) if secondary == 4 else product(eligible_four, eligible_other)
        for i, j in axis_pairs:
            if i != j and population(four[i] | other[j]) >= count - 6:
                by_axes[i, j].append(context)
    three_shapes = tuple(arrangements(by_axes, 3, secondary))
    print("geometric templates with three transversals after axis-capacity filter", len(three_shapes), flush=True)
    for shape in three_shapes:
        for context in by_axes[shape[0]]:
            check(context, shape)
    print("templates covering the hard pivots", sorted(covers.items()))
    print("passing pivot and separate fixed-line bounds", sorted(prelim.items()))
    print("passing joint fixed-line signs or full checks with at most one mover", sorted(joint.items()))
    print("deletions not eliminated by this branch", len(unresolved))
    assert not joint


if __name__ == "__main__":
    main()
