"""Pivot-capacity census for disjoint four-new axes and smaller selected lines."""
from collections import Counter
from itertools import combinations, product

from audit_low_usefulness import LINES, OLD, RICH, bits, cross, meet, population, side
from sixteen_disjoint_rich_four15 import rich_four_roles, rich_four_states, rows_with_single_old
from sixteen_general_bound15 import (ORIGIN, ORIGIN_SIDES, before_origin, deletion_rows,
                                    hard_with_origin, pivot_masks, pivot_masks_with_origin)
from sixteen_slim_minimum15 import deletion_orbits
from sixteen_two_slim15 import SLIM


def single_old_axes():
    points = {meet(LINES[i],LINES[j]) for i,j in combinations(RICH,2)}-{None}
    candidates = {cross(p,q) for p,q in combinations(points,2)}
    result = {}
    for line in candidates:
        old = tuple(j for j,p in enumerate(OLD) if not side(line,p))
        if len(old)==1:
            fixed = tuple(p for p in points if not side(line,p))
            assert len(fixed)==2
            result[line] = old[0],fixed
    return result


def auxiliary_roles(rows,hard,origin):
    slim = set()
    for i in SLIM:
        if i not in rows:
            continue
        order,score = rows[i]
        s = len(order)
        relevant = bits(j for j,p in enumerate(order) if hard & (1 << p))
        if origin:
            candidates = pivot_masks_with_origin(s,relevant,score,4,ORIGIN_SIDES[i],
                                                 sum(map(before_origin,order)))
        else:
            candidates = tuple((m,n,False) for m,n in pivot_masks(s,relevant,score,4))
        for m,n,o in candidates:
            assert not o
            if m or n:
                slim.add((bits(p for j,p in enumerate(order) if m & (1 << j)),n,False))
    hard_bits = tuple(1 << i for i in range(len(OLD)) if hard & (1 << i))
    pencil = {(0,2,False),*((m,1,False) for m in hard_bits)}
    if origin:
        pencil.update({(0,1,True),*((m,0,True) for m in hard_bits)})
    return slim,pencil


def short_frontiers(slim,pencil,identities):
    groups = {}
    for a,b in ((0,0),(0,1),(1,0),(2,0),(0,2),(1,1)):
        scores = {}
        for row in product(*([slim]*a+[pencil]*b)):
            mask = 0
            for m,_,_ in row:
                mask |= m
            center = sum(o for _,_,o in row)
            if center>1:
                continue
            value = sum(n for _,n,_ in row)
            if identities:
                subset = mask
                while True:
                    key = subset,bool(center)
                    scores[key] = max(scores.get(key,-1),value)
                    if not subset:
                        break
                    subset = (subset-1) & mask
            else:
                for population_bound in range(population(mask)+1):
                    key = population_bound,bool(center)
                    scores[key] = max(scores.get(key,-1),value)
        groups[a,b] = scores
    return groups


def admissible(roles,hard,origin,externals,identities,states=None):
    if states is None:
        states = rich_four_states(roles,hard,origin,identities,extra_old=4)
    result = set()
    new_needed = 8-origin
    size = population(hard)
    for (i,t,o,m),n in states.items():
        want = hard & ~m if identities else size-m
        for (a,b),scores in externals.items():
            if not 1<=t+a+b<=2 or i>16+origin-3*a-2*b:
                continue
            added = scores.get((want,True),-1)
            if o or not origin:
                added = max(added,scores.get((want,False),-1))
            if added>=0 and n+added>=new_needed:
                result.add((a,b,t,i))
    return result


def main():
    axes = single_old_axes()
    print("axes through one old point and two exterior rich-rich crossings",
          Counter(not side(l,ORIGIN) for l in axes),flush=True)
    coarse,exact = Counter(),Counter()
    for dead in deletion_orbits():
        hard,original = deletion_rows(dead)
        rows = rows_with_single_old(dead,original)
        for origin in (False,True):
            if origin:
                hard = hard_with_origin(original,((1 << len(OLD))-1)^bits(dead))
            rich = tuple(rich_four_roles(rows,hard,origin))
            slim,pencil = auxiliary_roles(rows,hard,origin)
            candidates = admissible(rich,hard,origin,short_frontiers(slim,pencil,False),False)
            if not candidates:
                continue
            for a,b,t in {(a,b,t) for a,b,t,_ in candidates}:
                coarse[origin,population(hard),a,b,t] += 3
            refined = admissible(rich,hard,origin,short_frontiers(slim,pencil,True),True)
            for a,b,t in {(a,b,t) for a,b,t,_ in refined}:
                totals = tuple(sorted(i for v,w,z,i in refined if (a,b,t)==(v,w,z)))
                exact[origin,population(hard),a,b,t,totals] += 3
    print("passing loose counts",sorted(coarse.items()))
    print("passing exact old identities",sorted(exact.items()))


if __name__=="__main__":
    main()
