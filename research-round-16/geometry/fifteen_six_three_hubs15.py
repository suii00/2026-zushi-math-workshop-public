"""Six axial points with all three exterior additions at original rich-line crossings."""
from collections import Counter
from itertools import combinations

from audit_low_usefulness import LINES, ON, RICH, bits, population, side
from fifteen_seven_collinear15 import HardPivots, background
from fifteen_six_collinear_exteriors15 import sparse_possible
from seven_general15 import possible_pivots
from sixteen_five_old_axis15 import incident, possible_finish
from sixteen_five_triangle15 import at, rich_on
from sixteen_general_bound15 import ORIGIN


def located_axes(dead, gap, arms, ordinary, exterior, stats):
    old, hard, score = background(dead)
    for axis in incident(gap):
        if axis in arms or any(not side(LINES[axis], p) for p in exterior):
            continue
        hits = {at(axis, i) for i in ordinary}
        if None in hits or hits.intersection(exterior):
            continue
        count = 6-len(hits)
        fixed = exterior + tuple(sorted(hits))
        if any(sum(not side(LINES[i], p) for p in fixed) != 2 for i in arms):
            continue
        stats['located', count] += 1
        todo = hard
        for i in (*arms, axis):
            covered = possible_pivots(old, fixed, (axis,)*count, i, hard & bits(ON[i]), score[i])
            if i in arms and not covered:
                break
            todo &= ~covered
        else:
            if not todo:
                stats['insertion', count] += 1
                assert not possible_finish(old, fixed, (), count, axis)


def main():
    pivot, stats = HardPivots(), Counter()
    hubs = sorted({at(i, j) for i, j in combinations(RICH, 2)} - {None, ORIGIN})
    for exterior in combinations(hubs, 3):
        stats['exterior triples'] += 1
        lines = set.union(*(rich_on(p) for p in exterior))
        loads = {i: sum(not side(LINES[i], q) for q in exterior) for i in lines}
        candidates = sorted(i for i in lines if loads[i] <= 2)
        for count in range(3, len(candidates)+1):
            for arms in combinations(candidates, count):
                ordinary = tuple(i for i in arms if loads[i] == 1)
                available, missing = pivot.outside_axis(tuple((i, 2) for i in arms), exterior, pivot.full)
                while available:
                    bit = available & -available
                    available -= bit
                    dead = pivot.deletions[bit.bit_length()-1]
                    gap = bits(q for q, mask in enumerate(missing) if mask & bit)
                    stats['initial', count, population(gap)] += 1
                    located_axes(dead, gap, arms, ordinary, exterior, stats)
                    if population(gap) <= 1 and sparse_possible(dead, None, None, arms, exterior,
                                                                other_limit=2):
                        stats['sparse rank survivors'] += 1
                        assert gap and any(gap & bits(ON[i]) for i in ordinary), (dead, gap, arms, exterior)
    print(sorted(stats.items(), key=str))


if __name__ == '__main__':
    main()
