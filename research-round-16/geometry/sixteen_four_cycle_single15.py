"""Cycle with one shared axial hit and at least one slim triple support."""
import argparse
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations

from audit_low_usefulness import LINES,OLD,OLD_SET,RICH,cross,meet,min_balance,side
from seven_general15 import samples_on_line
from sixteen_four_collinear_outside15 import ALL,arm_margin,fixed_witness,keep_high,mask_indices,old_bounds
from sixteen_four_cycle_distinct15 import nonrich_anchors
from sixteen_four_cycle_one_rich_distinct15 import options as mixed_options
from sixteen_four_five_triples15 import DELETIONS,old_masks
from sixteen_four_paw_distinct15 import minimum_rich_census
from sixteen_general_bound15 import ORIGIN
from sixteen_two_slim15 import SLIM,rich_through


@cache
def axial_candidates(q):
    return tuple(l for l in {cross(q,p) for p in OLD}
                 if sum(not side(l,p) for p in OLD)<=2)


def partial_cycles(a,b,axis,q,table,anchors,left):
    result = []
    for c in table[a].keys() & table[b].keys():
        if (left==0 and c in RICH) or (left==2 and c not in RICH):
            continue
        p,d = table[a][c],table[b][c]
        if p==q or d==q or p==d or not side(axis,p) or not side(axis,d):
            continue
        inside = int(c in RICH)+anchors[c].get(axis,0)
        result.append((c,p,d,len(rich_through(p))+len(rich_through(d))+inside))
    return result


def candidates(rich,minimum):
    anchors,_ = mixed_options() if rich else nonrich_anchors()
    supports = tuple(sorted((*SLIM,*RICH))) if rich else SLIM
    table = defaultdict(dict)
    for a,b in combinations(supports,2):
        if rich<2 and a in RICH and b in RICH:
            continue
        if q := meet(LINES[a],LINES[b]):
            table[a][b] = table[b][a] = q
    for a in supports:
        for b,q in table[a].items():
            if a>=b:
                continue
            left = rich-int(a in RICH)-int(b in RICH)
            if not 0<=left<=2:
                continue
            for axis in axial_candidates(q):
                if axis in (LINES[a],LINES[b]):
                    continue
                parts = partial_cycles(a,b,axis,q,table,anchors,left)
                needed = minimum-2-int(not side(axis,ORIGIN))-len(rich_through(q))
                ordered = sorted(parts,key=lambda row:row[-1],reverse=True)
                for pos,(c,p,r,d) in enumerate(ordered):
                    if 2*d<needed:
                        break
                    for e,s,t,more in ordered[pos+1:]:
                        if d+more<needed:
                            break
                        if int(c in RICH)+int(e in RICH)!=left:
                            continue
                        if len({p,r,s,t})!=4:
                            continue
                        interior = (cross(axis,LINES[c]),cross(axis,LINES[e]))
                        if not all(z and z[2] and z not in OLD_SET and z!=q for z in interior):
                            continue
                        if interior[0]==interior[1]:
                            continue
                        yield axis,(a,b,c,e),(p,r,s,t),(q,*interior)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--one-rich',action='store_true')
    parser.add_argument('--rich-arms',type=int,choices=(2,3),default=0)
    args = parser.parse_args()
    rich = int(args.one_rich) or args.rich_arms
    minimum = 2*rich+6
    slim = 4-rich
    print('deletion/origin orbits and minimum rich incidences',
          minimum_rich_census(False,slim,minimum)+minimum_rich_census(True,slim,minimum),minimum,flush=True)
    counts = Counter()
    unresolved = []
    for axis,arms,outside,inside in candidates(rich,minimum):
        counts['geometric placements'] += 1
        if counts['geometric placements']%100000==0:
            print('progress',dict(counts),flush=True)
        fixed = outside+inside
        mask = ALL
        for i in arms:
            mask &= arm_margin(i,sum(side(LINES[i],p) for p in fixed),1)
            if not mask:
                break
        if not mask:
            continue
        mask &= keep_high(*old_masks(axis),sum(side(axis,p) for p in outside))
        if not mask:
            continue
        counts['placements passing all five necessary margins'] += 1
        for i,line in enumerate(LINES):
            mask &= old_bounds(i,sum(side(line,p) for p in fixed))
            if not mask:
                break
        for index in mask_indices(mask):
            counts['deletion placements after old-line bounds'] += 1
            old = tuple(p for i,p in enumerate(OLD) if not DELETIONS[index] & (1 << i))
            if fixed_witness(old,fixed):
                continue
            counts['deletion placements after fixed-line bounds'] += 1
            for p in samples_on_line(axis,OLD+fixed):
                if p not in OLD_SET and p not in fixed and min_balance(old+fixed+(p,))>=3:
                    unresolved.append((index,axis,arms,fixed,p))
                    break
    print(dict(counts))
    print('unresolved',len(unresolved),unresolved[:10])
    assert not unresolved


if __name__=='__main__':
    main()
