"""Four non-axial hard supports with five collinear new points."""
from collections import Counter
from functools import cache, reduce
from itertools import combinations
from operator import or_

from audit_low_usefulness import LINES, OLD, RICH, bits, meet, population, side
from mixed_axis_sweep15 import may_pass
from seven_general15 import possible_pivots
from sixteen_five_outer15 import OLD_JOIN, ORIGIN, deletion_orbits, match, pivot_profile


@cache
def one_join_layouts(axis, arms):
    result = set()
    for join in arms:
        transversals = tuple(i for i in arms if i != join)
        hits = {meet(LINES[i], LINES[axis]) for i in transversals}
        if None in hits:
            continue
        for single in transversals:
            b, c = (i for i in transversals if i != single)
            for pairs, free in [(((join, b), (join, c)), single),
                                (((join, single), (b, c)), join)]:
                off = {meet(LINES[i], LINES[j]) for i, j in pairs}
                if None in off or ORIGIN in off or len(off) != 2 or any(not side(LINES[axis], p) for p in off):
                    continue
                fixed = tuple(sorted(hits | off))
                if all(sum(not side(LINES[i], p) for p in fixed) == 2 - (i == free) for i in arms):
                    result.add((fixed, free, 5 - len(hits)))
    return tuple(result)


@cache
def zero_join_layouts(axis, arms):
    hits = {meet(LINES[i], LINES[axis]) for i in arms}
    if None in hits:
        return ()
    result = set()

    def keep(pairs, free):
        off = {meet(LINES[i], LINES[j]) for i, j in pairs}
        if None in off or ORIGIN in off or len(off) != len(pairs):
            return
        if any(not side(LINES[axis], p) for p in off):
            return
        fixed = tuple(sorted(off | hits))
        if all(sum(not side(LINES[i], p) for p in fixed) == 2 - (i in free) for i in arms):
            result.add((fixed, tuple(sorted(free)), 5 - len(hits)))

    # Exterior degrees (2,1,1) or (2,2,0) on the four hard supports.
    for i, j in combinations(arms, 2):
        keep(((i, j),), tuple(k for k in arms if k not in (i, j)))
    for pairing in match(arms):
        # The third exterior point needs its own rich pivot line.
        for rich in RICH:
            if rich != axis and rich not in arms:
                keep(pairing, (rich,))
    return tuple(result)


def cover_axes(hard, pairs, axes):
    for arms in combinations(pairs, 4):
        left = hard & ~reduce(or_, (pairs[i] for i in arms), 0)
        assert population(left) >= 2
        if population(left) > 3:
            continue
        pts = [j for j in range(21) if left & (1 << j)]
        axis = OLD_JOIN[frozenset(pts[:2])]
        if axis not in arms and any(not left & ~m for m in axes.get(axis, ())):
            yield axis, arms


def covers(old, fixed, moving, hard, axes, rows, pairs):
    axis, *arms = axes
    todo = hard
    for line in (axis, *arms):
        cand = hard & bits(rows[line][0]) if line == axis else pairs[line]
        todo &= ~possible_pivots(old, fixed, moving, line, cand, rows[line][1])
    return not todo


def main():
    stats, zero = Counter(), Counter()
    for dead in deletion_orbits():
        hard, rows, pairs, axes = pivot_profile(dead)
        if population(hard) != 10:
            continue
        old = tuple(p for i, p in enumerate(OLD) if i not in dead)
        for axis, arms in cover_axes(hard, pairs, axes):
            stats['covers', 0] += 1
            for fixed, free, remaining in one_join_layouts(axis, arms):
                stats['layouts', remaining] += 1
                moving = (free,) + (axis,) * remaining
                if covers(old, fixed, moving, hard, (axis, *arms), rows, pairs):
                    stats['located', remaining] += 1
                    assert not may_pass(old + fixed, LINES[axis], remaining, LINES[free]), (dead, axis, arms)
            for fixed, free, remaining in zero_join_layouts(axis, arms):
                zero['layouts', len(free), remaining] += 1
                if any(line not in arms and len(rows.get(line, ((),))[0]) < 3 for line in free):
                    continue
                moving = free + (axis,) * remaining
                if covers(old, fixed, moving, hard, (axis, *arms), rows, pairs):
                    zero['located', len(free), remaining] += 1
                    assert not may_pass(old + fixed, LINES[axis], remaining, *(LINES[i] for i in free)), (dead, axis, arms)
    print('ten hard, four selected, one exterior join', sorted(stats.items()))
    print('ten hard, four transversals', sorted(zero.items()))


if __name__ == '__main__':
    main()
