"""Finite placement replay for disjoint four-new axes with a chosen short axis."""
import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product

from audit_low_usefulness import LINES, OLD, OLD_SET, ON, RICH, bits, cross, meet, min_balance, population, side
from seven_general15 import samples_on_line
from sixteen_disjoint_four_census15 import admissible, auxiliary_roles, short_frontiers
from sixteen_disjoint_rich_four15 import disjoint_four, rich_four_roles, rich_four_states, rows_with_single_old
from sixteen_general_bound15 import (CENTRAL, ORIGIN, before_origin, deletion_rows,
                                    hard_with_origin, pivot_masks, pivot_masks_with_origin)
from sixteen_one_triple_placements15 import occupancy_vectors
from sixteen_slim_minimum15 import deletion_orbits
from sixteen_two_slim15 import SLIM, rich_through


def catalogue():
    ext = {meet(LINES[i],LINES[j]) for i,j in combinations(RICH,2)}-{None}
    extra = {cross(p,q) for p in OLD for q in ext}
    extra = sorted(l for l in extra if sum(not side(l,p) for p in OLD)==1)
    equations = LINES+tuple(extra)
    data = {}
    indexed = (*SLIM,*range(len(LINES),len(equations)))
    for i in indexed:
        l = equations[i]
        on = tuple(j for j,p in enumerate(OLD) if not side(l,p))
        doubles = tuple(sorted(p for p in ext-{ORIGIN} if not side(l,p)))
        center = not side(l,ORIGIN)
        assert 1<=len(on)<=2 and len(doubles)+int(center)<= (2 if len(on)==1 else 1)
        positive = bits(j for j,p in enumerate(OLD) if side(l,p)>0)
        negative = bits(j for j,p in enumerate(OLD) if side(l,p)<0)
        data[i] = on,doubles,center,positive,negative
    return equations,data


EQUATIONS,DATA = catalogue()


@cache
def axis_groups(a,b,origin,incidences,four):
    ideal = 16+origin-3*a-2*b
    by_kind = (tuple(i for i in DATA if i<len(LINES)),tuple(i for i in DATA if i>=len(LINES)))
    cap_by_axis = {i:4+len(data[1])+2*int(origin and data[2]) for i,data in DATA.items()}
    if a+b==1:
        cases = ((i,) for i in by_kind[b])
    elif origin:
        if not b:
            return ()
        # All eight points are on the two chosen short lines in this case.
        centers = tuple(i for i in by_kind[1] if DATA[i][2])
        other = tuple(i for i in by_kind[b-1] if not DATA[i][2])
        cases = (tuple(sorted((i,j))) for i,j in product(centers,other)
                 if cap_by_axis[i]+cap_by_axis[j]>=incidences)
    elif a==b:
        left = tuple(i for i in by_kind[0] if cap_by_axis[i]>=incidences-6)
        right = tuple(i for i in by_kind[1] if cap_by_axis[i]>=incidences-5)
        cases = product(left,right)
    else:
        candidates = tuple(i for i in by_kind[b//2] if cap_by_axis[i]>=incidences-5-b//2)
        cases = combinations(candidates,2)
    result = []
    for axes in cases:
        centers = sum(origin and DATA[i][2] for i in axes)
        outside = 8-4*len(axes)
        if centers>1 or (origin and not centers and (not four or not outside)):
            continue
        cap = 2*outside+int(origin and not centers)
        cap += sum(cap_by_axis[i] for i in axes)
        assert cap<=ideal
        if cap>=incidences:
            result.append((axes,cap,bool(centers)))
    return tuple(result)


def known_short_options(i,dead,hard,origin,required_center=None,occupancy=4):
    return short_options(EQUATIONS[i],DATA[i],dead,hard,origin,required_center,occupancy)


def short_options(line,data,dead,hard,origin,required_center=None,occupancy=4):
    on,_,center,pos,neg = data
    kept = tuple(j for j in on if not dead & (1 << j))
    if not kept:
        return ()
    score = population(pos & ~dead)-population(neg & ~dead)
    local = bits(j for j,p in enumerate(kept) if hard & (1 << p))
    if origin:
        values = pivot_masks_with_origin(len(kept),local,score,occupancy,side(line,ORIGIN),
                                         sum(map(before_origin,kept)))
    else:
        values = tuple((m,n,False) for m,n in pivot_masks(len(kept),local,score,occupancy))
    if required_center is None:
        required_center = bool(origin and center)
    return tuple((bits(p for j,p in enumerate(kept) if m & (1 << j)),n) for m,n,o in values
                 if o==required_center and (m or n or o))


def supports(roles,hard,origin,t,incidences,short,short_center):
    ordinary = tuple((i,[(r,t,m,n) for r,t,_,m,n in row]) for i,row in roles)
    if not origin or short_center:
        yield from occupancy_vectors(ordinary,hard,short,incidences,origin,
                                     need_rich_triple=t,external_size=4)
        return
    for axis,row in roles:
        anchor = {(m,n) for r,l,o,m,n in row if l and o}
        if not anchor:
            continue
        reduced = tuple((i,opts) for i,opts in ordinary if i!=axis)
        extras = [(tuple(sorted((*ids,axis))),{(m | p,n+q) for (m,n),(p,q) in product(opts,anchor)})
                  for ids,opts in short]
        yield from occupancy_vectors(reduced,hard,extras,incidences-4,origin,
                                     need_rich_triple=t-1,external_size=4)


@cache
def crossing(i,j):
    p = meet(EQUATIONS[i],EQUATIONS[j])
    return p if p!=ORIGIN else None


def pair_positions(degrees,blocked,intersection=crossing):
    def visit(remaining,points):
        if not remaining:
            yield points
            return
        neighbors = {i:tuple(j for j in remaining if j!=i and (p := intersection(i,j))
                             and p not in blocked) for i in remaining}
        if any(d>len(neighbors[i]) for i,d in remaining.items()):
            return
        i = min(remaining,key=lambda k:(len(neighbors[k]),-remaining[k]))
        for partners in combinations(neighbors[i],remaining[i]):
            nxt = {j:d-(j in partners) for j,d in remaining.items()
                   if j!=i and d>(j in partners)}
            yield from visit(nxt,points+tuple(intersection(i,j) for j in partners))

    yield from visit(dict(degrees),())


@cache
def templates(support,short,cap,origin,incidences,require_shared=False):
    axes = tuple(i for i,r in support if r==4)
    if len(axes)==2:
        joint = meet(EQUATIONS[axes[0]],EQUATIONS[axes[1]])
        if require_shared and (joint is None or (joint==ORIGIN and not origin)):
            return ()
        if not require_shared and origin and joint==ORIGIN:
            return ()
    else:
        joint = None
    candidates = tuple(sorted({p for i in short for p in DATA[i][1]}))
    if require_shared:
        candidates = tuple(p for p in candidates if p!=joint)
    blocked = frozenset((joint,*candidates))
    deficit = cap-incidences
    base = (ORIGIN,) if origin else ()
    if require_shared:
        base = tuple(sorted({*base,joint}))
    result = []
    for n in range(max(0,len(candidates)-deficit),len(candidates)+1):
        for selected in combinations(candidates,n):
            if joint in selected:
                continue
            if any(i>=len(LINES) and not (origin and DATA[i][2])
                   and not set(DATA[i][1]) & set((*base,*selected)) for i in short):
                continue
            fixed = (*base,*selected)
            if not deficit and any(not rich_through(p)<={i for i,_ in support} for p in selected):
                continue
            need = {i:r-sum(not side(EQUATIONS[i],p) for p in fixed) for i,r in support}
            if min(need.values())<0:
                continue
            moving = 2*(8-len(fixed))-sum(need.values())
            if not 0<=moving<=deficit-(len(candidates)-n):
                continue
            choices = (i for i,d in need.items() if d) if moving else (None,)
            for axis in choices:
                degrees = tuple((i,d-(i==axis)) for i,d in need.items() if d>(i==axis))
                for other in pair_positions(degrees,blocked):
                    pts = tuple(sorted((*fixed,*other)))
                    if len(set(pts))+moving!=8:
                        continue
                    if all(sum(not side(EQUATIONS[i],p) for p in pts)+int(i==axis)==r for i,r in support):
                        result.append((pts,axis))
    return tuple(result)


def survives(old,fixed,moving,support,require_disjoint,extra=None):
    def equation(i):
        return extra[1] if extra and i==extra[0] else EQUATIONS[i]

    if min_balance(old+fixed)+int(moving is not None)<=2:
        return False
    if moving is None:
        return not require_disjoint or disjoint_four(fixed)
    return any((not require_disjoint or disjoint_four(fixed+(p,))) and min_balance(old+fixed+(p,))>=3
               for p in samples_on_line(equation(moving),OLD+fixed)
               if p not in OLD_SET and p not in fixed and p!=ORIGIN
               and all(side(equation(i),p) for i,_ in support if i!=moving))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--single-four",action="store_true")
    mode.add_argument("--shared-two",action="store_true")
    args = parser.parse_args()
    states_count,viable_count,choices,placements_count = (Counter() for _ in range(4))
    unresolved = []
    for dead in deletion_orbits():
        hard,ordinary = deletion_rows(dead)
        rows = rows_with_single_old(dead,ordinary)
        old = tuple(p for i,p in enumerate(OLD) if i not in dead)
        deleted = bits(dead)
        for origin in (False,True):
            if origin:
                hard = hard_with_origin(ordinary,((1 << len(OLD))-1)^deleted)
            # The separate unrestricted census leaves exactly this hard-set size.
            if population(hard)!=10:
                continue
            roles = tuple(rich_four_roles(rows,hard,origin))
            a,b = auxiliary_roles(rows,hard,origin)
            coarse_states = rich_four_states(roles,hard,origin,False,cap=14+origin,max_four=1)
            broad = admissible(roles,hard,origin,short_frontiers(a,b,False),False,coarse_states)
            def category(i,j,t):
                return (i or j) and (not args.single_four or i+j+t==1) and (
                    not args.shared_two or i+j==1 and t==1)
            if not any(category(i,j,t) for i,j,t,_ in broad):
                continue
            exact_states = rich_four_states(roles,hard,origin,True,extra_old=4,cap=14+origin,max_four=1)
            possible = {(i,j,t,u) for i,j,t,u in
                        admissible(roles,hard,origin,short_frontiers(a,b,True),True,exact_states)
                        if category(i,j,t)}
            if not possible:
                continue
            required = defaultdict(set)
            for (u,t,o,m),n in exact_states.items():
                required[u,t,o].add((hard & ~m,max(0,8-origin-n)))
            known_options = {}
            for i,j,t,u in sorted(possible):
                key = origin,i,j,t,u
                states_count[key] += 3
                assert 0<=16+origin-3*i-2*j-u<=1
                ext = {False:[],True:[]}
                cap_by_axes = {}
                for axes,cap,center in axis_groups(i,j,origin,u,t):
                    variants = (False,True) if args.shared_two and center else (center,)
                    for short_center in variants:
                        selected = []
                        for s in axes:
                            flag = bool(short_center and DATA[s][2])
                            if (s,flag) not in known_options:
                                known_options[s,flag] = known_short_options(s,deleted,hard,origin,flag)
                            selected.append(known_options[s,flag])
                        outstanding = required[u,t,origin and not short_center]
                        options = set()
                        for row in product(*selected):
                            mask = 0
                            for m,_ in row:
                                mask |= m
                            count = sum(n for _,n in row)
                            if any(not need & ~mask and missing<=count for need,missing in outstanding):
                                options.add((mask,count))
                        if options:
                            ext[short_center].append((axes,options))
                            cap_by_axes[axes] = cap
                            viable_count[key] += 3
                for center,extra in ext.items():
                    if not extra:
                        continue
                    for support in set(supports(roles,hard,origin,t,u,extra,center)):
                        short = tuple(s for s,_ in support if s in DATA)
                        choices[key] += 3
                        for fixed,moving in templates(support,short,cap_by_axes[short],origin,u,args.shared_two):
                            placements_count[key,int(moving is not None)] += 3
                            if survives(old,fixed,moving,support,not (args.single_four or args.shared_two)):
                                unresolved.append((dead,support,fixed,moving))
    print("census states",sorted(states_count.items()))
    print("short axes with exact pivot capacity",sorted(viable_count.items()))
    print("support vectors",sorted(choices.items()))
    print("placement templates",sorted(placements_count.items()))
    print("unresolved",len(unresolved),unresolved[:10])
    assert not unresolved


if __name__=="__main__":
    main()
