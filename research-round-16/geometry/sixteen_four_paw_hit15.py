"""Four triple supports form a triangle and a pendant, with one common axial hit."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations

from audit_low_usefulness import LINES, OLD, cross, meet, side
from mixed_axis_sweep15 import event, may_pass
from sixteen_four_collinear_outside15 import arm_margin, intervals, keep_high, mask_indices
from sixteen_four_cycle_double15 import nonzero_old
from sixteen_four_five_triples15 import DELETIONS, old_masks


def arm_graphs():
    by_point = defaultdict(set)
    for i,j in combinations(range(len(LINES)),2):
        if p := meet(LINES[i],LINES[j]):
            by_point[p].update((i,j))
    for center,axes in by_point.items():
        for three in combinations(sorted(axes),3):
            for tail in three:
                a,b = (i for i in three if i!=tail)
                for base in range(len(LINES)):
                    if base in three:
                        continue
                    hits = tuple(meet(LINES[i],LINES[base]) for i in (a,b,tail))
                    if None in hits or len(set(hits))!=3:
                        continue
                    yield (center,*hits[:2]),hits[2],(a,b,base,tail)


@cache
def carrier_signs(carrier,lines):
    events = tuple(event(carrier,line) for line in lines)
    cuts = [cut for cut,_ in events if cut is not None]
    return {tuple(s if cut is None or cut<t else -s if cut>t else 0
                  for cut,s in events) for _,_,t in intervals(cuts)}


def templates(outside,common,arms):
    a,b,base,tail = arms
    chosen = tuple(LINES[i] for i in arms)
    for axis in {cross(common,p) for p in OLD} - set(chosen):
        if any(not side(axis,p) for p in outside):
            continue
        inner = tuple(meet(axis,LINES[i]) for i in (a,b))
        if None in inner or len(set((*inner,common)))!=3:
            continue
        fixed = (*outside,common,*inner)
        shifts = tuple(sum(side(line,p) for p in fixed) for line in chosen)
        outer_shift = sum(side(axis,p) for p in outside)
        loose = arm_margin(tail,shifts[-1],1)
        for i,d in zip(arms[:-1],shifts[:-1]):
            loose &= arm_margin(i,d,2)
        if not loose:
            continue
        inner_signs = tuple(row for row in carrier_signs(axis,chosen) if all(row))
        outer_signs = tuple(row for row in carrier_signs(LINES[tail],(*chosen,axis))
                            if all((*row[:3],row[-1])))
        masks = old_masks(axis)
        eligible = 0
        for row in outer_signs:
            high = loose & keep_high(*masks,outer_shift+row[-1])
            if not high:
                continue
            for other in inner_signs:
                candidate = high
                for i,d,s,t in zip(arms,shifts,row,other):
                    candidate &= arm_margin(i,d+s+t,0)
                    if not candidate:
                        break
                eligible |= candidate
        if eligible:
            yield axis,fixed,eligible


def main():
    counts = Counter()
    unresolved = []
    for outside,common,arms in arm_graphs():
        counts['outside graphs'] += 1
        base,tail = arms[2:]
        if any(not arm_margin(i,sum(side(LINES[i],p) for p in outside+(common,)),
                               4 if i==base else 3) for i in arms):
            continue
        counts['outside graphs passing loose individual margins'] += 1
        for axis,fixed,eligible in templates(outside,common,arms):
            counts['placements passing five joint support margins'] += 1
            for i,line in enumerate(LINES):
                if not eligible:
                    break
                eligible &= nonzero_old(i,sum(side(line,p) for p in fixed))
            for index in mask_indices(eligible):
                counts['deletion placements after fixed old-line bounds'] += 1
                old = tuple(p for i,p in enumerate(OLD) if not DELETIONS[index] & (1 << i))
                if may_pass(old+fixed,axis,1,LINES[tail]):
                    unresolved.append((index,axis,arms,fixed))
    print(dict(counts))
    print('unresolved',len(unresolved),unresolved[:10])
    assert not unresolved


if __name__=='__main__':
    main()
