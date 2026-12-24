"""One selected exterior triple in the five-new branch; L is an original determined line."""
from collections import Counter
from functools import cache, lru_cache, reduce
from itertools import combinations
from operator import or_

from audit_low_usefulness import BASE, LINES, OLD, OLD_SIGNS, ON, RICH, bits, population, side
from mixed_axis_sweep15 import may_pass
from seven_general15 import possible_pivots
from sixteen_five_old_axis15 import incident, possible_finish
from sixteen_five_outer15 import ORIGIN, deletion_orbits, pivot_profile
from sixteen_five_three_axes15 import three_masks
from sixteen_five_triangle15 import at


@cache
def possible_triple_axes(left):
    points = tuple(j for j in range(21) if left & (1 << j))
    needed = max(0, len(points)-3)
    return tuple(sorted({m for group in combinations(points, needed) for m in incident(bits(group))}))


@cache
def five_arm_axes(arms):
    # At most two arms can use C. With five distinct arms at least three must
    # meet M at only A or B, so M contains an external rich-rich crossing.
    crossings = {at(i, j) for i, j in combinations(arms, 2)} - {None}
    return {m for m, line in enumerate(LINES) if m not in arms and any(not side(line, p) for p in crossings)}


@lru_cache(maxsize=32768)
def exterior(m, arms):
    result = set()
    for nc in range(3):
        for at_c in combinations(arms, nc):
            if nc == 2:
                c = at(*at_c)
                if c is None or c == ORIGIN or not side(LINES[m], c):
                    continue
                if any(not side(LINES[i], c) for i in arms if i not in at_c):
                    continue
            else:
                c = None
            for nj in range(min(nc, 5-len(arms)) + 1):
                for joins in combinations(at_c, nj):
                    on_m = tuple(i for i in arms if i not in at_c or i in joins)
                    hubs = {at(m, i) for i in on_m}
                    if None in hubs or len(hubs) > 2:
                        continue
                    if any(not side(LINES[i], p) for i in at_c if i not in joins for p in hubs):
                        continue
                    fixed = tuple(sorted(hubs | ({c} if c else set())))
                    free_m = (m,) * (2-len(hubs))
                    transversals = tuple(i for i in arms if i not in joins)
                    if c:
                        c_options = [()]
                    elif at_c:
                        c_options = [at_c]
                    else:
                        c_options = [(i,) for i in RICH if i not in arms and i != m]
                    for other in c_options:
                        result.add((fixed, free_m+other, transversals))
    return tuple(result)


@lru_cache(maxsize=32768)
def layouts(m, l, arms):
    result = set()
    shared = at(m, l)
    for off, free, transversals in exterior(m, arms):
        if l in free or any(not side(LINES[l], p) for p in off):
            continue
        hits = {shared} | {at(l, i) for i in transversals}
        if None in hits or len(hits) > 5:
            continue
        fixed = tuple(sorted(hits | set(off)))
        if any(sum(not side(LINES[i], p) for p in fixed)+free.count(i) != 2 for i in arms):
            continue
        if sum(not side(LINES[m], p) for p in fixed) + free.count(m) != 3:
            continue
        result.add((fixed, free, 5-len(hits)))
    return tuple(result)


def check_deletion(dead, counts):
    hard, rows, pairs, axes = pivot_profile(dead)
    triples = three_masks(hard, rows)
    unions = {i: reduce(or_, v, 0) for i, v in triples.items()}
    assert all(population(mask) <= 2 for mask in unions.values())
    old = tuple(p for i, p in enumerate(OLD) if i not in dead)
    # L may be determined by two of the original points even when fewer than
    # two were retained. Allow all of its remaining hard points in this case.
    for i, order in enumerate(ON):
        if i not in rows:
            pts = tuple(j for j in order if j not in dead)
            rows[i] = pts, BASE[i] - sum(OLD_SIGNS[j][i] for j in dead)
            axes[i] = (bits(pts) & hard,)
    for n in range(3, 6):
        if population(hard) > 2*n+5:
            continue
        for arms in combinations(pairs, n):
            left = hard & ~reduce(or_, (pairs[i] for i in arms), 0)
            if population(left) > 5:
                continue
            allowed_m = possible_triple_axes(left)
            if n == 5:
                allowed_m = five_arm_axes(arms).intersection(allowed_m)
            for m in allowed_m:
                if m not in triples or m in arms:
                    continue
                rest = left & ~unions[m]
                if population(rest) > 3 or not exterior(m, arms):
                    continue
                for l in incident(rest):
                    if l == m or l in arms or at(l, m) is None:
                        continue
                    if not any(not (left & ~mm) & ~am for mm in triples[m] for am in axes.get(l, (0,))):
                        continue
                    for fixed, free, k in layouts(m, l, arms):
                        if any(i not in arms and i != m and len(rows[i][0]) < 3 for i in free):
                            continue
                        counts['layouts', n, k, len(free)] += 1
                        todo = hard
                        moving = free + (l,) * k
                        for i in (l, m, *arms):
                            todo &= ~possible_pivots(old, fixed, moving, i, hard & bits(rows[i][0]), rows[i][1])
                        if todo:
                            continue
                        counts['located', n, k, len(free)] += 1
                        if len(free) == 2 and not k:
                            assert not may_pass(old+fixed, LINES[free[0]], 1, LINES[free[1]])
                        else:
                            assert not possible_finish(old, fixed, free, k, l), (dead, m, l, arms, fixed, free)


def main():
    # A two-original slim triple axis contains at most one fresh double-rich
    # crossing. A rich axis already consumes one rich incidence at every hub.
    doubles = {at(i, j) for i, j in combinations(RICH, 2)} - {None}
    assert all(sum(not side(line, p) for p in doubles) <= 1
               for i, line in enumerate(LINES) if i not in RICH)
    counts = Counter()
    for dead in deletion_orbits():
        check_deletion(dead, counts)
    print('one selected triple on original L, by arms, free axial, free exterior', sorted(counts.items()))


if __name__ == '__main__':
    main()
