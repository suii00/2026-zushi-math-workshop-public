"""Two exterior rich crossings and a third exterior on a single rich line."""
from collections import Counter
from functools import cache
from itertools import combinations

from audit_low_usefulness import LINES, OLD, OLD_SET, ON, RICH, bits, cross, population, side
from fifteen_seven_collinear15 import HardPivots, background
from fifteen_six_collinear_exteriors15 import sparse_possible
from four_triples import primitive
from seven_general15 import possible_pivots
from shared_four_placements15 import DeletionScreen
from sixteen_five_old_axis15 import incident, possible_finish
from sixteen_five_three_axes15 import affine_order
from sixteen_five_triangle15 import at, rich_on
from sixteen_general_bound15 import ORIGIN


@cache
def rich_cells(carrier, axis=None, markers=()):
    line = LINES[carrier]
    boundaries = RICH if axis is None else (*RICH, axis)
    cuts = {p for i in boundaries if i != carrier and (p := cross(line, LINES[i])) and p[2]}
    cuts.update(p for p in (*OLD, *markers) if not side(line, p))
    ordered = sorted(cuts, key=affine_order)
    a, b, _ = line
    direction = primitive((b, -a, 0))
    if direction[:2] < (0, 0):
        direction = tuple(-v for v in direction)

    def between(p, q, sign=1):
        return primitive(tuple(u+sign*v for u, v in zip(p, q)))

    samples = (*ordered, between(ordered[0], direction, -1), between(ordered[-1], direction),
               *(between(p, q) for p, q in zip(ordered, ordered[1:])))
    return tuple(p for p in samples if p not in OLD_SET and len(rich_on(p)) == 1)


def exterior_rotations(dead, axis, arms, exterior, axial, count):
    old, hard, score = background(dead)
    if abs(score[axis]+sum(side(LINES[axis], p) for p in exterior)) < 3:
        return False
    fixed = exterior + axial
    possible = {0}
    for i in sorted(set.union(*(rich_on(p) for p in exterior))):
        line = LINES[i]
        known = [(p, 21+j) for j, p in enumerate(fixed) if not side(line, p)]
        off = score[i]+sum(side(line, p) for p in fixed)
        held = [(OLD[j], j) for j in ON[i] if OLD[j] in old]
        hit = at(i, axis)
        choices = set() if i in arms else {0}
        for added in (0, 1):
            if added and (not count or not hit or hit in fixed):
                continue
            load = len(known)+added
            if load > 2 or (i in arms and load != 2):
                continue
            minimum = DeletionScreen.floor(off, count-added)
            ordered = sorted(held+known+([(hit, 30)] if added else []), key=lambda pair: affine_order(pair[0]))
            pivots = [label for j, (_, label) in enumerate(ordered) if abs(2*j+1-len(ordered)) > minimum]
            if i in arms and not any(j < 21 and hard & (1 << j) for j in pivots):
                continue
            choices.add(bits(j-21 for j in pivots if 21 <= j < 24))
        possible = {u | v for u in possible for v in choices}
        if not possible:
            return False
    return 7 in possible


def original_axes(dead, gap, carrier, arms, ordinary, hubs, stats):
    old, hard, score = background(dead)
    for axis in incident(gap):
        if axis == carrier or axis in arms or any(not side(LINES[axis], p) for p in hubs):
            continue
        hits = {at(axis, i) for i in ordinary}
        if None in hits or hits.intersection(hubs):
            continue
        axial = tuple(sorted(hits))
        fixed = hubs+axial
        count = 6-len(axial)
        free = (carrier,)+(axis,)*count
        if any(sum(not side(LINES[i], p) for p in fixed)+int(i == carrier) != 2 for i in arms):
            continue
        todo = hard
        for i in (*arms, axis):
            covered = possible_pivots(old, fixed, free, i, hard & bits(ON[i]), score[i])
            if i in arms and not covered:
                break
            todo &= ~covered
        else:
            if todo:
                continue
            stats['located hard covers', count] += 1
            if possible_finish(old, fixed, (carrier,), count, axis):
                stats['two-carrier sign survivors'] += 1
                for q in rich_cells(carrier, axis, axial):
                    if q in fixed or not side(LINES[axis], q):
                        continue
                    stats['located exterior cells'] += 1
                    assert not exterior_rotations(dead, axis, arms, hubs+(q,), axial, count)


def main():
    pivot, stats = HardPivots(), Counter()
    hits = sorted({at(i, j) for i, j in combinations(RICH, 2)} - {None, ORIGIN})
    for hubs in combinations(hits, 2):
        incident_rich = rich_on(hubs[0]) | rich_on(hubs[1])
        for carrier in RICH:
            loads = {i: int(i == carrier)+sum(not side(LINES[i], p) for p in hubs)
                     for i in incident_rich | {carrier}}
            candidates = sorted(i for i in loads if loads[i] <= 2)
            for n in range(3, len(candidates)+1):
                for arms in combinations(candidates, n):
                    ordinary = tuple(i for i in arms if loads[i] == 1)
                    available, missing = pivot.outside_axis(tuple((i, 2) for i in arms), hubs, pivot.full)
                    while available:
                        bit = available & -available
                        available -= bit
                        dead = pivot.deletions[bit.bit_length()-1]
                        gap = bits(q for q, mask in enumerate(missing) if mask & bit)
                        stats['initial', n, population(gap)] += 1
                        original_axes(dead, gap, carrier, arms, ordinary, hubs, stats)
                        if population(gap) > 1:
                            continue
                        if any(gap & bits(ON[i]) for i in ordinary):
                            stats['occupied transversal'] += 1
                            continue
                        for q in rich_cells(carrier):
                            stats['sparse exterior cells'] += 1
                            assert not sparse_possible(dead, None, None, arms, hubs+(q,), other_limit=2)
    print(sorted(stats.items(), key=str))


if __name__ == '__main__':
    main()
