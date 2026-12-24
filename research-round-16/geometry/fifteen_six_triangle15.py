"""Six axial additions with three exteriors whose three joins are original secants."""
from collections import Counter
from itertools import combinations

from audit_low_usefulness import LINES, OLD_SET, ON, RICH, bits, cross, population, side
from fifteen_seven_collinear15 import HardPivots, background
from fifteen_six_collinear_exteriors15 import sparse_possible
from seven_general15 import possible_pivots
from sixteen_five_old_axis15 import incident, possible_finish
from sixteen_five_triangle15 import at, triangles


def original_axes(dead, gap, sides, active, arms, exterior, stats):
    old, hard, score = background(dead)
    triple_count = sum(load == 3 for _, load in sides)
    for axis in incident(gap):
        if any(not side(LINES[axis], p) for p in exterior) or axis in arms:
            continue
        hits = {at(axis, i) for i in active}
        if None in hits or len(hits) > 6 or hits.intersection(exterior):
            continue
        fixed = exterior + tuple(sorted(hits))
        count = 6-len(hits)
        if any(sum(not side(LINES[i], p) for p in fixed) != load for i, load in sides):
            continue
        if any(sum(not side(LINES[i], p) for p in fixed) != 2 for i in arms):
            continue
        todo = hard
        for i in (*(i for i, _ in sides), *arms, axis):
            covered = possible_pivots(old, fixed, (axis,)*count, i, hard & bits(ON[i]), score[i])
            if i in arms and not covered:
                break
            todo &= ~covered
        else:
            if not todo:
                stats['located hard covers', triple_count, count] += 1
                assert not possible_finish(old, fixed, (), count, axis)


def main():
    pivot, stats = HardPivots(), Counter()
    five = tuple(i for i in RICH if len(ON[i]) >= 4)
    assert len(five) == 3 and all(len(ON[i]) == 5 for i in five)
    for a, b in combinations(five, 2):
        vertex = cross(LINES[a], LINES[b])
        assert vertex in OLD_SET
    for tri, exterior, transverse in triangles():
        stats['exterior triangles'] += 1
        for t in range(4):
            for triples in combinations(tri, t):
                sides = tuple((i, 2+int(i in triples)) for i in tri)
                for n in range(len(transverse)+1):
                    for arms in combinations(transverse, n):
                        active = triples+arms
                        supports = sides+tuple((i, 2) for i in arms)
                        available, missing = pivot.outside_axis(supports, exterior, pivot.full, tri)
                        while available:
                            bit = available & -available
                            available -= bit
                            dead = pivot.deletions[bit.bit_length()-1]
                            gap = bits(q for q, mask in enumerate(missing) if mask & bit)
                            stats['initial', t, population(gap)] += 1
                            if population(gap) <= 1 and not any(gap & bits(ON[i]) for i in active):
                                stats['sparse orders', t] += 1
                                assert not sparse_possible(dead, None, None, arms, exterior, side_loads=sides)
                            original_axes(dead, gap, sides, active, arms, exterior, stats)
    print(sorted(stats.items(), key=str))


if __name__ == '__main__':
    main()
