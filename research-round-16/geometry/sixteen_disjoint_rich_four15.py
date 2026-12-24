"""Two disjoint four-new axes when every selected support is old-rich."""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations

from audit_low_usefulness import (BASE, LINES, OLD, OLD_SET, OLD_SIGNS, ON, RICH,
                                  bits, cross, meet, min_balance, population, side)
from seven_general15 import samples
from sixteen_general_bound15 import (CENTRAL, ORIGIN, ORIGIN_SIDES, before_origin,
                                    deletion_rows, hard_with_origin, pivot_masks,
                                    pivot_masks_with_origin)
from sixteen_general_placements15 import placements
from sixteen_one_triple_placements15 import occupancy_vectors
from sixteen_slim_minimum15 import deletion_orbits


def rows_with_single_old(dead,rows):
    result = rows.copy()
    for i in range(len(LINES)):
        if i not in result:
            order = tuple(j for j in ON[i] if j not in dead)
            if order:
                result[i] = order,BASE[i]-sum(OLD_SIGNS[j][i] for j in dead)
    return result


def rich_four_roles(rows,hard,origin,allow_three=False):
    for i in RICH:
        central = origin and i in CENTRAL
        options = [(int(central),False,False,0,0)]
        if i in rows:
            order,score = rows[i]
            s = len(order)
            relevant = bits(j for j,p in enumerate(order) if hard & (1 << p))
            for r in ((1,2,3,4) if allow_three else (1,2,4)):
                if origin:
                    values = pivot_masks_with_origin(s,relevant,score,r,ORIGIN_SIDES[i],
                                                     sum(map(before_origin,order)))
                else:
                    values = tuple((m,n,False) for m,n in pivot_masks(s,relevant,score,r))
                for m,n,center in values:
                    if m or n or center:
                        cover = bits(p for j,p in enumerate(order) if m & (1 << j))
                        options.append((r,r==4,center,cover,n))
        if len(options)>1 or central:
            yield i,options


def rich_four_states(roles,hard,origin,identities,extra_old=0,cap=None,max_four=2):
    if cap is None:
        cap = 16+origin
    size = population(hard)
    remaining = [0]*(len(roles)+1)
    for j in reversed(range(len(roles))):
        remaining[j] = remaining[j+1]
        for _,_,_,m,_ in roles[j][1]:
            remaining[j] |= m
    dp = {(0,0,False,0):0}
    for j,(_,entries) in enumerate(roles):
        opts = {(r,t,o,m if identities else population(m),n) for r,t,o,m,n in entries}
        nxt = {}
        for (i,t,o,m),new in dp.items():
            for r,q,center,mask,n in opts:
                if i+r>cap or t+q>max_four:
                    continue
                old = m | mask if identities else min(size,m+mask)
                if identities and population(hard & ~(old | remaining[j+1]))>extra_old:
                    continue
                state = i+r,t+q,o or center,old
                nxt[state] = max(nxt.get(state,-1),new+n)
        dp = nxt
    return dp


def size_options(roles,hard,origin,identities):
    needed = hard if identities else population(hard)
    new = 8-origin
    return {(i,t) for (i,t,o,m),n in rich_four_states(roles,hard,origin,identities).items()
            if t and o==origin and m==needed and n>=new}


def vectors(roles,hard,origin,incidences,four):
    without_anchor = tuple((i,[(r,t,m,n) for r,t,_,m,n in opts]) for i,opts in roles)
    if not origin:
        yield from occupancy_vectors(without_anchor,hard,(),incidences,False,need_rich_triple=four)
    else:
        for axis,opts in roles:
            for occupancy in (3,4):
                anchor = {(m,n) for r,_,o,m,n in opts if r==occupancy and o}
                if not anchor:
                    continue
                ordinary = tuple((i,a) for i,a in without_anchor if i!=axis)
                extra = (((axis,),anchor),)
                yield from occupancy_vectors(ordinary,hard,extra,incidences-occupancy,True,
                                             need_rich_triple=four-int(occupancy==4),
                                             external_size=occupancy)


@cache
def placements_for(support,origin,require_disjoint,require_shared=False):
    axes = tuple(i for i,r in support if r==4)
    blocked = frozenset()
    fixed = (ORIGIN,) if origin else ()
    if (require_disjoint or require_shared) and len(axes)==2:
        i,j = axes
        between = meet(LINES[i],LINES[j])
        if require_shared:
            if between is None or (between==ORIGIN and not origin):
                return ()
            fixed = tuple(sorted({*fixed,between}))
        elif origin and between==ORIGIN:
            return ()
        blocked = frozenset((between,))
    counts = {i:r-sum(not side(LINES[i],p) for p in fixed) for i,r in support}
    if min(counts.values())<0:
        return ()
    movers = 2*(8-len(fixed))-sum(counts.values())
    assert movers in (0,1)
    out = []
    for moving in (tuple(i for i,n in counts.items() if n) if movers else (None,)):
        demand = tuple((i,n-int(i==moving)) for i,n in counts.items() if n>int(i==moving))
        for rest in placements(demand,blocked):
            points = tuple(sorted((*fixed,*rest)))
            if len(set(points))+movers!=8:
                continue
            if all(sum(not side(LINES[i],p) for p in points)+int(i==moving)==r for i,r in support):
                out.append((points,moving))
    return tuple(out)


def disjoint_four(fresh):
    equations = {cross(p,q) for p,q in combinations(fresh,2)}
    four = [bits(j for j,p in enumerate(fresh) if not side(l,p)) for l in equations]
    four = [m for m in four if population(m)==4]
    return any(not (m & n) for m,n in combinations(four,2))


def candidate_survives(old,fixed,moving,support,require_disjoint):
    if min_balance(old+fixed)+int(moving is not None)<=2:
        return False
    if moving is None:
        return not require_disjoint or disjoint_four(fixed)
    used = tuple(i for i,_ in support if i!=moving)
    return any((not require_disjoint or disjoint_four(fixed+(p,))) and min_balance(old+fixed+(p,))>=3
               for p in samples(moving,OLD+fixed)
               if p not in OLD_SET and p not in fixed and p!=ORIGIN
               and all(side(LINES[i],p) for i in used))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--all-rich",action="store_true")
    mode.add_argument("--single-four",action="store_true")
    mode.add_argument("--shared-two",action="store_true")
    args = parser.parse_args()
    disjoint = not (args.all_rich or args.single_four or args.shared_two)
    census,total,shapes = (Counter() for _ in range(3))
    survivors = []
    for dead in deletion_orbits():
        hard,ordinary = deletion_rows(dead)
        rows = rows_with_single_old(dead,ordinary)
        for origin in (False,True):
            if origin:
                hard = hard_with_origin(ordinary,((1 << len(OLD))-1)^bits(dead))
            roles = tuple(rich_four_roles(rows,hard,origin,args.all_rich))
            if origin and not any(o for _,entries in roles for _,_,o,_,_ in entries):
                continue
            if not size_options(roles,hard,origin,False):
                continue
            possible = size_options(roles,hard,origin,True)
            if args.single_four:
                possible = {(i,t) for i,t in possible if t==1}
            if args.shared_two:
                possible = {(i,t) for i,t in possible if t==2}
            if not possible:
                continue
            assert all(i==16 or (i==17 and origin) for i,_ in possible)
            census[origin,population(hard),tuple(sorted(possible))] += 3
            old = tuple(p for j,p in enumerate(OLD) if j not in dead)
            for incidences,four in sorted(possible):
                for support in set(vectors(roles,hard,origin,incidences,four)):
                    total[origin,incidences,four] += 3
                    for fixed,moving in placements_for(support,origin,disjoint,args.shared_two):
                        shapes[origin,incidences,four,int(moving is not None)] += 3
                        if candidate_survives(old,fixed,moving,support,disjoint):
                            survivors.append((dead,support,fixed,moving))
    print("deletion choices",sorted(census.items()))
    print("support vectors",sorted(total.items()))
    print("placement templates",sorted(shapes.items()))
    print("unresolved",len(survivors),survivors[:10])
    assert not survivors


if __name__=="__main__":
    main()
