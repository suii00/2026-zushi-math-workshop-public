"""Exhaust all 153 original determined carriers for every hard-support pattern."""
from collections import Counter
from functools import cache, reduce
from itertools import combinations
from operator import or_

from audit_low_usefulness import BASE, LINES, OLD, OLD_SIGNS, ON, bits, min_balance, population
from collinear_insert15 import insert
from mixed_axis_sweep15 import may_pass
from seven_general15 import one_point_survives
from sixteen_five_four15 import covers, one_join_layouts, zero_join_layouts
from sixteen_five_outer15 import deletion_orbits, layouts, pivot_profile
from sixteen_five_transversals15 import five_layouts


@cache
def incident(mask):
    return tuple(i for i, pts in enumerate(ON) if not mask & ~bits(pts))


@cache
def geometries(n, joins, axis, arms):
    if n == 4 and joins == 0:
        return zero_join_layouts(axis, arms)
    if n == 4 and joins == 1:
        return tuple((fixed, (free,), count) for fixed, free, count in one_join_layouts(axis, arms))
    if n == 5 and joins == 0:
        return tuple((fixed, (free,), count) for fixed, free, count in five_layouts(axis, arms))
    return tuple((fixed, (), 8 - len(fixed)) for fixed in layouts(axis, arms, joins))


def possible_finish(old, fixed, free, count, axis):
    base = old + fixed
    if min_balance(base) + count + len(free) <= 2:
        return False
    if free and count:
        return may_pass(base, LINES[axis], count, *(LINES[i] for i in free))
    if free or count == 1:
        assert len(free) <= 1
        return one_point_survives(old, fixed, free[0] if free else axis, False)
    if count >= 2:
        return insert(base, LINES[axis], count, 3) is not None
    return True


def main():
    stats = Counter()
    for dead in deletion_orbits():
        hard, rows, pairs, axes = pivot_profile(dead)
        size = population(hard)
        old = tuple(p for i, p in enumerate(OLD) if i not in dead)
        for axis, old_points in enumerate(ON):
            if axis not in rows:
                # Even if both determining originals were deleted, their carrier
                # is still a possible real line for the five additions.
                pts = tuple(j for j in old_points if j not in dead)
                rows[axis] = pts, BASE[axis] - sum(OLD_SIGNS[j][axis] for j in dead)
                axes[axis] = (bits(pts) & hard,)

        for n, joins in [(4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)]:
            if 3 + 2*n < size:
                continue
            for arms in combinations(pairs, n):
                left = hard & ~reduce(or_, (pairs[i] for i in arms), 0)
                if population(left) > 3:
                    continue
                for axis in incident(left):
                    if axis in arms or (left and not any(not left & ~m for m in axes.get(axis, ()))):
                        continue
                    stats[size, n, joins, 'axes'] += 1
                    for fixed, free, count in geometries(n, joins, axis, arms):
                        stats[size, n, joins, 'layouts'] += 1
                        if any(line not in arms and len(rows[line][0]) < 3 for line in free):
                            continue
                        if covers(old, fixed, free + (axis,) * count, hard, (axis, *arms), rows, pairs):
                            stats[size, n, joins, 'located'] += 1
                            assert not possible_finish(old, fixed, free, count, axis), (dead, axis, arms)
    print('all original carriers', sorted(stats.items()))


if __name__ == '__main__':
    main()
