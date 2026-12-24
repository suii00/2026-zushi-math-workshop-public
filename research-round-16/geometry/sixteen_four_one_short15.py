"""One non-rich selected line and at least one four-new selected line."""
import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations

from audit_low_usefulness import LINES, OLD, bits, meet, population, side
from sixteen_disjoint_four_census15 import auxiliary_roles
from sixteen_disjoint_rich_four15 import rich_four_roles, rich_four_states, rows_with_single_old
from sixteen_disjoint_short_four15 import DATA, EQUATIONS, known_short_options, pair_positions, survives
from sixteen_general_bound15 import (ORIGIN, ORIGIN_SIDES, before_origin, deletion_rows,
                                    hard_with_origin, pivot_masks, pivot_masks_with_origin)
from sixteen_one_triple_placements15 import occupancy_vectors
from sixteen_slim_minimum15 import deletion_orbits
from sixteen_two_slim15 import SLIM, rich_through


def short_three(rows,hard,origin):
    roles = set()
    for i in SLIM:
        if i not in rows or len(rows[i][0])!=2:
            continue
        order,score = rows[i]
        relevant = bits(j for j,p in enumerate(order) if hard & (1 << p))
        if origin:
            options = pivot_masks_with_origin(2,relevant,score,3,ORIGIN_SIDES[i],
                                             sum(map(before_origin,order)))
        else:
            options = tuple((m,n,False) for m,n in pivot_masks(2,relevant,score,3))
        for mask,n,center in options:
            if mask or n:
                coverage = bits(p for j,p in enumerate(order) if mask & (1 << j))
                roles.add((coverage,n,center))
    return roles


def candidate_counts(states,extra,hard,origin,exact):
    groups = defaultdict(set)
    size = population(hard)
    for (incid,t,center,covered),new in states.items():
        need = (hard & ~covered) if exact else size-covered
        n = max(0,8-origin-new)
        for kind,options in enumerate(extra):
            if incid>14+origin-(kind==1) or not 1<=t+int(kind!=0)<=2:
                continue
            if any(n<=got and (not origin or center or flag)
                   and ((need & ~mask)==0 if exact else population(mask)>=need)
                   for mask,got,flag in options):
                groups[kind,incid,t].add((need,n,center))
    return groups


@cache
def short_axes(kind,origin,incid):
    r = 3 if kind==0 else 4
    out = []
    for i,(_,doubles,center,_,_) in DATA.items():
        if (kind==2)!=(i>=len(LINES)):
            continue
        on = origin and center
        cap = 16-r+len(doubles)+int(origin)+int(on)
        if cap>=incid:
            out.append((i,r,cap,on))
    return tuple(out)


def support_vectors(roles,hard,origin,four,target,extras,short_owns_origin,r):
    basic = tuple((i,[(u,t,m,n) for u,t,_,m,n in row]) for i,row in roles)
    if not origin or short_owns_origin:
        yield from occupancy_vectors(basic,hard,extras,target,origin,
                                     need_rich_triple=four,external_size=r)
        return
    for i,row in roles:
        ordinary = tuple((j,values) for j,values in basic if j!=i)
        for length in (3,4):
            if four<int(length==4):
                continue
            orig = {(m,n) for u,_,center,m,n in row if u==length and center}
            if not orig:
                continue
            paired = [(axes,{(m | p,n+q) for m,n in options for p,q in orig}) for axes,options in extras]
            for support in occupancy_vectors(ordinary,hard,paired,target-length,True,
                                             need_rich_triple=four-int(length==4),external_size=r):
                yield tuple(sorted((*support,(i,length))))


@cache
def crossing(i,j):
    p = meet(EQUATIONS[i],EQUATIONS[j])
    return p if p!=ORIGIN else None


@cache
def placements(support,ext,origin,incid,cap):
    shortage = cap-incid
    assert 0<=shortage<=1
    points = DATA[ext][1]
    selected_lines = {i for i,_ in support}
    center = (ORIGIN,) if origin else ()
    result = []
    for n in range(max(0,len(points)-shortage),len(points)+1):
        for anchored in combinations(points,n):
            if ext>=len(LINES) and not anchored and not (origin and DATA[ext][2]):
                continue
            if shortage==0 and any(not rich_through(p)<=selected_lines for p in anchored):
                continue
            fixed = (*center,*anchored)
            need = {i:r-sum(not side(EQUATIONS[i],p) for p in fixed) for i,r in support}
            if min(need.values())<0:
                continue
            movable = 2*(8-len(fixed))-sum(need.values())
            if not 0<=movable<=shortage-len(points)+n:
                continue
            choices = (i for i,d in need.items() if d) if movable else (None,)
            for axis in choices:
                rest = tuple((i,d-(i==axis)) for i,d in need.items() if d>(i==axis))
                for other in pair_positions(rest,frozenset(points),crossing):
                    shape = tuple(sorted((*fixed,*other)))
                    if len(set(shape))+movable!=8:
                        continue
                    if all(sum(not side(EQUATIONS[i],p) for p in shape)+int(i==axis)==r for i,r in support):
                        result.append((shape,axis))
    return tuple(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--single-four",action="store_true")
    args = parser.parse_args()
    counts,total,shapes = (Counter() for _ in range(3))
    unresolved = []
    for dead in deletion_orbits():
        hard,ordinary = deletion_rows(dead)
        rows = rows_with_single_old(dead,ordinary)
        old = tuple(p for j,p in enumerate(OLD) if j not in dead)
        deleted = bits(dead)
        for origin in (False,True):
            if origin:
                hard = hard_with_origin(ordinary,((1 << len(OLD))-1)^deleted)
            roles = tuple(rich_four_roles(rows,hard,origin,allow_three=True))
            slim,pencil = auxiliary_roles(rows,hard,origin)
            ext = short_three(rows,hard,origin),slim,pencil
            four_limit = 1 if args.single_four else 2
            loose = rich_four_states(roles,hard,origin,False,cap=14+origin,max_four=four_limit)
            if not candidate_counts(loose,ext,hard,origin,False):
                continue
            exact = rich_four_states(roles,hard,origin,True,extra_old=2,
                                     cap=14+origin,max_four=four_limit)
            for (kind,incid,four),required in candidate_counts(exact,ext,hard,origin,True).items():
                if four+int(kind!=0)>four_limit:
                    continue
                key = origin,kind,incid,four
                counts[key] += 3
                assert 0<=14+origin-int(kind==1)-incid<=1
                by_center = {True:[],False:[]}
                capacity = {}
                max_occupancy = {i:max(r for r,t,_,_,_ in entries if four or not t) for i,entries in roles}
                occupancy = 3 if kind==0 else 4
                for i,r,cap,on in short_axes(kind,origin,incid):
                    if cap==incid:
                        mandatory = Counter(j for p in DATA[i][1] for j in rich_through(p))
                        if any(number>max_occupancy.get(j,0) for j,number in mandatory.items()):
                            continue
                    for own in ((True,False) if on else (False,)):
                        keys = {(m,n) for m,n,o in required if not origin or own or o}
                        options = {(m,n) for m,n in known_short_options(i,deleted,hard,origin,own,r)
                                   if any(not want & ~m and n>=need for want,need in keys)}
                        if options:
                            by_center[own].append(((i,),options))
                            capacity[i] = cap
                for own,extras in by_center.items():
                    if not extras:
                        continue
                    for support in set(support_vectors(roles,hard,origin,four,incid,extras,own,occupancy)):
                        total[key] += 3
                        i, = (s for s,_ in support if s in DATA)
                        for fixed,moving in placements(support,i,origin,incid,capacity[i]):
                            shapes[key,int(moving is not None)] += 3
                            if survives(old,fixed,moving,support,False):
                                unresolved.append((dead,support,fixed,moving))
    print("census states",sorted(counts.items()))
    print("support vectors",sorted(total.items()))
    print("placement templates",sorted(shapes.items()))
    print("unresolved",len(unresolved),unresolved[:10])
    assert not unresolved


if __name__=="__main__":
    main()
