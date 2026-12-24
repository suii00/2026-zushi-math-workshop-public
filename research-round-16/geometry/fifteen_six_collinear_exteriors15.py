"""Six collinear additions and three exterior additions on one original secant."""
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations
from operator import or_

from audit_low_usefulness import LINES, OLD, OLD_SET, ON, RICH, bits, population, side
from fifteen_seven_collinear15 import HardPivots, background
from seven_general15 import possible_pivots, samples_on_line
from shared_four_placements15 import DeletionScreen, sign_row
from sixteen_five_old_axis15 import incident, possible_finish
from sixteen_five_three_axes15 import affine_order
from sixteen_five_triangle15 import at


def transverse_groups():
    for m in range(len(LINES)):
        hits = [(i, at(m, i)) for i in RICH if i != m and at(m, i)]
        for n in range(2, 7):
            for subset in combinations(hits, n):
                arms, points = zip(*subset)
                exterior = tuple(sorted(set(points)))
                if len(exterior) <= 3:
                    yield m, arms, exterior


def original_axes(dead, gap, m, load, arms, outside, stats):
    old, hard, score = background(dead)
    nf = 3-len(outside)
    for l in incident(gap):
        if l in (m, *arms) or any(not side(LINES[l], q) for q in outside):
            continue
        axial = {at(l, i) for i in arms}
        if None in axial or any(not side(LINES[m], q) for q in axial):
            continue
        if load == 4:
            x = at(l, m)
            if x is None or x in outside or x in axial:
                continue
            axial.add(x)
        fixed = outside+tuple(sorted(axial))
        na = 6-len(axial)
        free = (l,)*na+(m,)*nf
        stats['original layouts', load, na, nf] += 1
        remaining = hard
        for i in (*arms, m, l):
            possible = possible_pivots(old, fixed, free, i, hard & bits(ON[i]), score[i])
            if i in arms and not possible:
                break
            remaining &= ~possible
        else:
            if not remaining:
                stats['original hard covers', load, na, nf] += 1
                assert not possible_finish(old, fixed, (m,)*nf, na, l)


@lru_cache(maxsize=250000)
def roles(dead, i, r, exterior, shift, hard):
    held = [q for q in ON[i] if q not in dead]
    axial = r-len(exterior)
    if axial not in (0, 1):
        return ()
    floor = DeletionScreen.floor(background(dead)[2][i]+shift, 6-axial)
    entries = sorted([(affine_order(OLD[q]), q) for q in held] +
                     [(affine_order(p), 21+j) for j, p in exterior])
    size = len(entries)+axial
    result = set()
    for inserted in combinations(range(size), axial):
        known = iter(q for _, q in entries)
        labels = [24 if j in inserted else next(known) for j in range(size)]
        good = [q for j, q in enumerate(labels) if abs(2*j+1-size) > floor]
        result.add((hard & bits(q for q in good if q < 21),
                    bits(q-21 for q in good if 21 <= q < 24), good.count(24)))
    return result


def sparse_possible(dead, m, load, arms, exterior, extra=(), other_limit=None, side_loads=()):
    hard = background(dead)[1]
    choices = list(extra)
    prescribed = dict(side_loads)
    if m is not None:
        prescribed[m] = load
    lines = (*prescribed, *(j for j in RICH if j not in prescribed))
    for i in lines:
        signs = [sign_row(q)[i] for q in exterior]
        known = tuple((j, p) for j, p in enumerate(exterior) if not signs[j])
        loads = (prescribed[i],) if i in prescribed else (2,) if i in arms else (len(known), len(known)+1)
        if other_limit is not None and i not in prescribed and i not in arms:
            loads = tuple(r for r in loads if r <= other_limit)
            if not loads:
                continue
        row = {value for r in loads for value in roles(dead, i, r, known, sum(signs), hard)
               if i not in arms or value[0]}
        if not row:
            return False
        if row != {(0, 0, 0)}:
            choices.append(row)
    suffix = [0]*(len(choices)+1)
    for j in reversed(range(len(choices))):
        suffix[j] = suffix[j+1] | reduce(or_, (mask for mask, _, _ in choices[j]), 0)
    states = {(0, 0): 0}
    for j, options in enumerate(choices):
        nxt = {}
        for (covered, ext), count in states.items():
            for mask, other, axial in options:
                union = covered | mask
                if population(hard & ~(union | suffix[j+1])) <= 1:
                    key = union, ext | other
                    nxt[key] = max(nxt.get(key, -1), count+axial)
        states = nxt
    return any(ext == 7 and n >= 2+population(hard & ~covered)
               for (covered, ext), n in states.items())


@lru_cache(maxsize=1024)
def exterior_samples(m, exterior):
    if len(exterior) == 3:
        return (exterior,)
    assert len(exterior) == 2
    return tuple(exterior+(q,) for q in samples_on_line(LINES[m], OLD+exterior)
                 if q not in OLD_SET and q not in exterior)


def main():
    pivots, stats = HardPivots(), Counter()
    for m, arms, outside in transverse_groups():
        for load in (3, 4):
            supports = tuple((i, 2) for i in arms)+((m, load),)
            coarse, _ = pivots.outside_axis(supports, (), pivots.full, (m,))
            if not coarse:
                continue
            eligible, missing = pivots.outside_axis(supports, outside, coarse, (m,))
            while eligible:
                bit = eligible & -eligible
                eligible -= bit
                gap = bits(q for q, mask in enumerate(missing) if mask & bit)
                dead = pivots.deletions[bit.bit_length()-1]
                original_axes(dead, gap, m, load, arms, outside, stats)
                if population(gap) <= 1:
                    stats['sparse layouts', load, len(outside)] += 1
                    for exterior in exterior_samples(m, outside):
                        stats['sparse samples', load, len(outside)] += 1
                        assert not sparse_possible(dead, m, load, arms, exterior)
    print(sorted(stats.items(), key=str))


if __name__ == '__main__':
    main()
