"""Three collinear exterior additions on a nonoriginal line serving no rotation."""
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations, product
from operator import or_

from audit_low_usefulness import LINES, OLD, ON, RICH, bits, cross, meet, population, side
from fifteen_general15 import deletions, retained_rows, roles
from fifteen_seven_collinear15 import HardPivots, background
from fifteen_six_collinear_exteriors15 import sparse_possible
from seven_general15 import possible_pivots
from shared_four_placements15 import DeletionScreen
from sixteen_five_old_axis15 import incident, possible_finish
from sixteen_five_three_axes15 import affine_order
from sixteen_five_triangle15 import at, rich_on
from sixteen_general_bound15 import ORIGIN


def no_hub(counts):
    for dead in deletions():
        hard, rows, full = retained_rows(dead)
        if population(hard) != 9 or full != 3:
            continue
        counts['three full five-original lines'] += 1
        arm_options = [i for i, options in roles(rows, hard)
                       if any(r == 2 and population(m) == 2 and new >= 1 for r, m, new in options)]
        assert len(arm_options) < 3


@lru_cache(maxsize=160000)
def single_exterior_roles(dead, i, known, shift, hard, r):
    old = [q for q in ON[i] if q not in dead]
    floor = DeletionScreen.floor(background(dead)[2][i]+shift, 9-r-int(known is None))
    entries = [(affine_order(OLD[q]), q) for q in old]
    if known is not None:
        entries.append((affine_order(known), 21))
    kept = [q for _, q in sorted(entries)]
    remaining = r-int(known is not None)
    size = len(kept)+remaining
    results = set()
    for added in combinations(range(size), remaining):
        fixed = iter(kept)
        labels = [22 if j in added else next(fixed) for j in range(size)]
        good = [q for j, q in enumerate(labels) if abs(2*j+1-size) > floor]
        mask = hard & bits(q for q in good if q < 21)
        results.add((mask, (21 if known is not None else 22) in good))
    return results


def one_hub(pivots, counts):
    for a, b in combinations(RICH, 2):
        p = at(a, b)
        if p is None or p == ORIGIN:
            continue
        for c, d in combinations([i for i in RICH if i not in (a, b) and side(LINES[i], p)], 2):
            lines = (a, b, c, d)
            for n in (3, 4):
                for arms in combinations(lines, n):
                    eligible, _ = pivots.outside_axis(tuple((i, 2) for i in arms), (p,), pivots.full)
                    while eligible:
                        bit = eligible & -eligible
                        eligible -= bit
                        dead = pivots.deletions[bit.bit_length()-1]
                        hard = background(dead)[1]
                        counts['one hub coarse', n] += 1
                        rows = []
                        for j, i in enumerate(lines):
                            options = [(m, int(e) << max(0, j-1))
                                       for r in ((2,) if i in arms else (1, 2))
                                       for m, e in single_exterior_roles(dead, i, p if j < 2 else None,
                                                                         side(LINES[i], p), hard, r)
                                       if (i not in arms or m) and (j < 2 or e)]
                            rows.append(options)
                        for plan in product(*rows):
                            ext = reduce(or_, (e for _, e in plan), 0)
                            if ext == 7:
                                counts['one hub exterior assignments'] += 1
                                covered = reduce(or_, (m for i, (m, _) in zip(lines, plan) if i in arms), 0)
                                assert population(hard & ~covered) > 3


def exterior_triples():
    hubs = {at(i, j) for i, j in combinations(RICH, 2)} - {None, ORIGIN}
    carriers = {cross(p, q) for p, q in combinations(hubs, 2)} - set(LINES)
    for m in carriers:
        points = {meet(m, LINES[i]) for i in RICH} - {None, ORIGIN}
        for triple in combinations(sorted(points), 3):
            if sum(p in hubs for p in triple) >= 2:
                yield triple


def original_axes(dead, gap, arms, exterior, counts):
    old, hard, score = background(dead)
    for l in incident(gap):
        if l in arms or any(not side(LINES[l], p) for p in exterior):
            continue
        axial = {at(l, i) for i in arms}
        if None in axial or axial & set(exterior):
            continue
        n = 6-len(axial)
        fixed = exterior+tuple(sorted(axial))
        if any(sum(not side(LINES[i], q) for q in fixed) != 2 for i in arms):
            continue
        counts['two or more hubs, located', n] += 1
        remaining = hard
        for i in (*arms, l):
            mask = possible_pivots(old, fixed, (l,)*n, i, hard & bits(ON[i]), score[i])
            if i in arms and not mask:
                break
            remaining &= ~mask
        else:
            if not remaining:
                counts['two or more hubs, hard cover', n] += 1
                assert not possible_finish(old, fixed, (), n, l)


def many_hubs(pivots, counts):
    for exterior in exterior_triples():
        counts['two or more hubs, triples'] += 1
        rich = sorted(reduce(or_, (rich_on(q) for q in exterior), set()))
        for n in range(3, len(rich)+1):
            for arms in combinations(rich, n):
                eligible, missing = pivots.outside_axis(tuple((i, 2) for i in arms), exterior, pivots.full)
                while eligible:
                    bit = eligible & -eligible
                    eligible -= bit
                    dead = pivots.deletions[bit.bit_length()-1]
                    gap = bits(q for q, mask in enumerate(missing) if mask & bit)
                    original_axes(dead, gap, arms, exterior, counts)
                    if population(gap) <= 1:
                        counts['two or more hubs, sparse checks'] += 1
                        assert not sparse_possible(dead, None, 0, arms, exterior)


def main():
    pivots, counts = HardPivots(), Counter()
    no_hub(counts)
    one_hub(pivots, counts)
    many_hubs(pivots, counts)
    print(sorted(counts.items(), key=str))


if __name__ == '__main__':
    main()
