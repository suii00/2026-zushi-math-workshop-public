"""Two selected triangle sides and one transverse hard-pivot support."""
from collections import Counter
from itertools import combinations

from audit_low_usefulness import LINES, ON, bits, population, side
from fifteen_seven_collinear15 import HardPivots, background
from seven_general15 import possible_pivots
from sixteen_five_old_axis15 import incident, possible_finish
from sixteen_five_open15 import arm_options
from sixteen_five_triangle15 import at, rich_on


def geometries():
    for a, b in combinations(range(len(LINES)), 2):
        z = at(a, b)
        if z is None:
            continue
        for i in rich_on(z) - {a, b}:
            yield a, b, z, None, None, i
        for carrier in (a, b):
            for p, arms in arm_options(carrier, z):
                if len(arms) == 1 and arms[0] not in (a, b):
                    yield a, b, z, p if carrier == a else None, p if carrier == b else None, arms[0]


def main():
    pivot, stats = HardPivots(), Counter()
    for i in range(len(LINES)):
        once = twice = 0
        for possible in pivot.line_options(i, (), 0, 3, 6).values():
            assert not twice & possible
            twice |= once & possible
            once |= possible
    for a, b, z, x, y, arm in geometries():
        fixed = tuple(p for p in (z, x, y) if p is not None)
        free = tuple(i for i, p in ((a, x), (b, y)) if p is None)
        supports = ((a, 3), (b, 3), (arm, 2))
        available, missing = pivot.outside_axis(supports, fixed, pivot.full, (a, b))
        stats['templates', len(free)] += 1
        while available:
            bit = available & -available
            available -= bit
            dead = pivot.deletions[bit.bit_length()-1]
            gap = bits(q for q, mask in enumerate(missing) if mask & bit)
            stats['initial', len(free), population(gap)] += 1
            assert population(gap) == 3
            old, hard, score = background(dead)
            for axis in incident(gap):
                if axis in (a, b, arm) or any(not side(LINES[axis], p) for p in fixed):
                    continue
                hits = {at(axis, i) for i, _ in supports}
                if None in hits or hits.intersection(fixed):
                    continue
                known = fixed+tuple(sorted(hits))
                count = 6-len(hits)
                movers = free+(axis,)*count
                if any(sum(not side(LINES[i], p) for p in known)+free.count(i) != r for i, r in supports):
                    continue
                todo = hard
                for i in (a, b, arm, axis):
                    possible = possible_pivots(old, known, movers, i, hard & bits(ON[i]), score[i])
                    if i == arm and not possible:
                        break
                    todo &= ~possible
                else:
                    if not todo:
                        stats['located', len(free), count] += 1
                        assert not possible_finish(old, known, free, count, axis)
    print(sorted(stats.items(), key=str))


if __name__ == '__main__':
    main()
