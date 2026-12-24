"""One rich triple support, other short triple supports, and a four-new axis."""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations

from audit_low_usefulness import BASE, LINES, OLD, OLD_SIGNS, ON, RICH, bits, meet, population
from seven_general15 import (DELETIONS, compatible_fixed_lines, might_survive, pivot_profile,
                              placements, possible, possible_pivots)


@cache
def high_options(axis, rich, three):
    join = meet(LINES[axis],LINES[rich])
    if join is None:
        return ()
    shorts = {}
    for i in range(len(LINES)):
        if i in RICH or i == axis:
            continue
        p,q = meet(LINES[i],LINES[axis]),meet(LINES[i],LINES[rich])
        if p is not None and q is not None and len({p,q,join}) == 3:
            shorts[i] = (p,q)
    if not three:
        return tuple(((i,),tuple(sorted((join, *points)))) for i,points in shorts.items())
    result = []
    for i,j in combinations(shorts,2):
        p = meet(LINES[i],LINES[j])
        if p is None:
            continue
        points = {join,p,*shorts[i],*shorts[j]}
        if len(points) == 6:
            result.append(((i,j),tuple(sorted(points))))
    return tuple(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--short-axis", action="store_true")
    parser.add_argument("--three-triples", action="store_true")
    args = parser.parse_args()
    short_axis, three = args.short_axis, args.three_triples
    lo = (1 if three else 2)+int(short_axis)
    hi = lo+1
    cover_count, shapes, pass_fixed, pass_all = (Counter() for _ in range(4))
    for dead in DELETIONS:
        hard,pair,active = pivot_profile(dead)
        size = population(hard)
        if size > (2 if short_axis else 3)+2*(3 if three else 2)+2*hi:
            continue
        old = tuple(p for i,p in enumerate(OLD) if i not in dead)
        scores = tuple(base - sum(OLD_SIGNS[j][i] for j in dead) for i,base in enumerate(BASE))
        axes, rich, short = {}, {}, {}
        for i, ids in enumerate(ON):
            order = tuple(j for j in ids if j not in dead)
            if not order:
                continue
            if (i not in RICH) == short_axis:
                cover = hard & bits(order[k] for k in possible(len(order),scores[i],4))
                if cover:
                    axes[i] = cover
            if len(order) >= 2:
                cover = hard & bits(order[k] for k in possible(len(order),scores[i],3))
                if cover:
                    (rich if i in RICH else short)[i] = cover
        for q in (lo,hi):
            if size > (2 if short_axis else 3)+2*(3 if three else 2)+2*q:
                continue
            for chosen in combinations(pair,q):
                left = hard
                for j in chosen:
                    left &= ~pair[j]
                if population(left) > (2 if short_axis else 3)+2*(3 if three else 2):
                    continue
                for axis,axis_mask in axes.items():
                    if axis in chosen:
                        continue
                    after_axis = left & ~axis_mask
                    if population(after_axis) > 2*(3 if three else 2):
                        continue
                    for t,t_mask in rich.items():
                        if t==axis or t in chosen:
                            continue
                        after_rich = after_axis & ~t_mask
                        if population(after_rich) > (4 if three else 2):
                            continue
                        for extra,points in high_options(axis,t,three):
                            if any(i not in short for i in extra):
                                continue
                            uncovered = after_rich
                            for s in extra:
                                uncovered &= ~short[s]
                            if uncovered:
                                continue
                            high = (axis,t)+extra
                            supports = chosen+high
                            masks = tuple(pair[i] for i in chosen)+(axis_mask,t_mask)+tuple(short[i] for i in extra)
                            cover_count[size,q] += 1
                            for fixed,moving in placements(supports,(2,)*q+(4,3)+(3,)*len(extra),
                                                          tuple(sorted(points))):
                                key = size,q,len(moving)
                                shapes[key] += 1
                                actual = 0
                                for i,mask in zip(supports,masks):
                                    actual |= possible_pivots(old,fixed,moving,i,mask,scores[i])
                                if hard & ~actual or not might_survive(old,fixed,moving,active,False):
                                    continue
                                pass_fixed[key] += 1
                                if compatible_fixed_lines(old,fixed,moving,supports,False):
                                    pass_all[key] += 1
                                    print("unresolved",dead,supports,fixed,moving,flush=True)
    print("short axis / three useful triples",short_axis,three)
    print("covers",sorted(cover_count.items()))
    print("templates",sorted(shapes.items()))
    print("passing pivot and separate fixed-line bounds",sorted(pass_fixed.items()))
    print("unresolved after fixed-line joint signs",sorted(pass_all.items()))


if __name__ == "__main__":
    main()
