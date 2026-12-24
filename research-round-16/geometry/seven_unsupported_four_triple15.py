"""A one-old four-new axis with one useful triple and at least thirteen hard pivots."""
import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations

from audit_low_usefulness import LINES, OLD, ON, RICH, bits, cross, meet, population, side
from seven_general15 import DELETIONS, pivot_profile, placements, possible
from seven_single_four_high import balanced_line, passes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pairs", type=int, choices=(5,6), required=True)
    parser.add_argument("--hard11",action="store_true")
    args = parser.parse_args()
    q = args.pairs
    central = {i for i in RICH if not side(LINES[i], (0,0,1))}
    origin = (0,0,1)
    external_pairs = {}
    for i,line in enumerate(LINES):
        if i not in RICH:
            external_pairs[i] = tuple((j,k) for j,k in combinations(RICH,2)
                                      if (p:=meet(LINES[j],LINES[k])) is not None and not side(line,p))

    @cache
    def six_outsiders(chosen,high):
        side_lines = set(chosen)-central
        for i,j in external_pairs[high]:
            if {i,j} <= side_lines:
                remaining, = side_lines-{i,j}
                p = meet(LINES[i],LINES[j])
                v = meet(LINES[remaining],LINES[high])
                if v is not None and p != v and all(side(LINES[k],s) for k in central for s in (p,v)):
                    return origin,p,v
    contexts = defaultdict(list)
    for dead in DELETIONS:
        hard,pair,active = pivot_profile(dead)
        size = population(hard)
        if (size != 11 if args.hard11 else size < 13 or size > 2*q+3):
            continue
        k_masks = {}
        for i,delta in active:
            if q==6 and i in RICH:
                continue
            order = [j for j in ON[i] if j not in dead]
            mask = hard & bits(order[r] for r in possible(len(order),delta,3))
            if mask:
                k_masks[i] = mask
        old = tuple(p for i,p in enumerate(OLD) if i not in dead)
        for chosen in combinations(pair,q):
            if q == 6 and not central <= set(chosen):
                continue
            selected = set(chosen)
            left = hard
            for i in chosen:
                left &= ~pair[i]
            if population(left)>3:
                continue
            for high,mask in k_masks.items():
                if high in chosen:
                    continue
                if q==5:
                    if high in RICH and not central <= selected | {high}:
                        continue
                    if high not in RICH and not central <= selected and not any(
                            i in selected and j in selected for i,j in external_pairs[high]):
                        continue
                elif six_outsiders(chosen,high) is None:
                    continue
                remaining = left & ~mask
                if population(remaining)>1:
                    continue
                pivots = remaining or hard
                for i,p in enumerate(OLD):
                    if pivots & (1 << i):
                        contexts[p,chosen,high].append((dead,old))
    print("pivot, pair supports and triple support choices",len(contexts),flush=True)
    found, unresolved = Counter(), Counter()
    old_lines = frozenset(LINES)
    for (pivot,chosen,high),deletions in contexts.items():
        supports = chosen+(high,)
        anchor = {p for i,j in combinations(supports,2) if (p:=meet(LINES[i],LINES[j])) is not None}
        for axis in {cross(pivot,p) for p in anchor} - old_lines:
            join = meet(axis,LINES[high])
            if join is None:
                continue
            if q == 5:
                shapes = placements(supports,(2,)*q+(3,4),(join,),axis)
            else:
                ext = six_outsiders(chosen,high)
                hits = {meet(axis,LINES[i]) for i in chosen} | {join}
                if None in hits or not 3 <= len(hits) <= 4 or any(not side(axis,p) for p in ext):
                    continue
                shapes = ((tuple(sorted(hits | set(ext))),(-1,)*(4-len(hits))),)
            for fixed,free in shapes:
                if len(free)>2:
                    continue
                found[len(free)] += 1
                for dead,old in deletions:
                    if None in free:
                        adjust = not balanced_line(old+fixed,len(free))
                    else:
                        motion = tuple((axis,False) if l==-1 else (LINES[l],True) for l in free)
                        adjust = passes(old,pivot,axis,fixed,motion)
                    if adjust:
                        unresolved[len(free)] += 1
                        print("unresolved",dead,pivot,chosen,high,axis,fixed,free,flush=True)
    print("templates by free points",sorted(found.items()))
    print("unresolved",sorted(unresolved.items()))


if __name__ == "__main__":
    main()
