"""Exactly five 3-new lines, all supported by published pairs, in a 17+7 set."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

from audit_low_usefulness import BASE, LINES, OLD, OLD_SIGNS, ON, cross, meet, min_balance, side
from seven_general15 import DELETIONS
from seven_six_triples import RICHSET, through
from seven_two_four_hard11 import check_fixed_axis_pair


def catalog():
    incident=defaultdict(set)
    for s,t in combinations(LINES,2):
        p=meet(s,t)
        if p:
            incident[p].update((s,t))
    centers={p:S for p,S in incident.items() if len(S)>=3}
    grids=set()
    for o,available in centers.items():
        for rays in combinations(available,3):
            for a,b in permutations(rays,2):
                for rich in RICHSET-set(rays):
                    x,y=meet(a,rich),meet(b,rich)
                    if not x or not y or x==y: continue
                    for u,v in product(set(through(x))-{rich,a},set(through(y))-{rich,b}):
                        if u==v or u in available or v in available: continue
                        ends=tuple(meet(s,t) for s,t in product(rays,(u,v)))
                        if None not in ends and len(set(ends+(o,)))==7:
                            grids.add(tuple(sorted(ends+(o,))))
    pencils=set()
    for (a,sa),(b,sb) in combinations(centers.items(),2):
        ab=cross(a,b)
        if ab not in sa: continue
        for ss,tt in product(combinations(sa-{ab},2),combinations(sb-{ab},2)):
            ends=tuple(meet(s,t) for s,t in product(ss,tt))
            if None not in ends and len(set(ends+(a,b)))==6:
                pencils.add((ab,tuple(sorted(ends+(a,b)))))
    return grids,pencils


def old_masks(moving):
    universe=(1<<len(DELETIONS))-1
    accepted=[]
    for i,indices in enumerate(ON):
        on=set(indices)
        by_score=defaultdict(int)
        for j,dead in enumerate(DELETIONS):
            if len(on)-sum(k in on for k in dead)>=2:
                by_score[BASE[i]-sum(OLD_SIGNS[k][i] for k in dead)]|=1<<j
        accepted.append({v:universe^sum(by_score[s] for s in range(-v-2+moving,-v+3-moving))
                         for v in range(-7,8)})
    return universe,accepted


def remaining(fixed, masks):
    survivors,accepted=masks
    for i,line in enumerate(LINES):
        survivors &= accepted[i][sum(side(line,p) for p in fixed)]
        if not survivors: break
    while survivors:
        low=survivors & -survivors
        dead=DELETIONS[low.bit_length()-1]
        yield tuple(p for j,p in enumerate(OLD) if j not in dead)
        survivors^=low


def main():
    grids,pencils=catalog()
    print("old-supported 3-by-2 grids with a rich transverse pair",len(grids),flush=True)
    print("old-supported two-pencil patterns (before requiring a rich pair)",len(pencils),flush=True)
    fixed_masks=old_masks(0)
    counts=Counter()
    for grid in sorted(grids):
        for old in remaining(grid,fixed_masks):
            counts["grid surviving old lines"]+=1
            assert min_balance(old+grid)<=2
    moving_masks=old_masks(1)
    for axis,fixed in sorted(pencils):
        for old in remaining(fixed,moving_masks):
            counts["pencil surviving robust old lines"]+=1
            # If any fixed determined line has imbalance <=1, one further
            # real point cannot make its final imbalance exceed 2.
            if min_balance(old+fixed)<=1: continue
            counts["exact one-variable sweeps"]+=1
            assert not check_fixed_axis_pair(old,fixed,axis)
    print("deletions per template",len(DELETIONS),"remaining counts",dict(counts),"survivors",0)


if __name__=="__main__":
    main()
