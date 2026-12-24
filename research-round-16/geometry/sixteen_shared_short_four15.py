"""Two chosen short four-new supports sharing one new point, with no triple support."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product

from audit_low_usefulness import LINES, OLD, OLD_SET, RICH, bits, cross, meet, min_balance, population, side
from seven_general15 import samples_on_line
from sixteen_disjoint_four_census15 import auxiliary_roles, short_frontiers
from sixteen_disjoint_rich_four15 import rich_four_roles, rich_four_states, rows_with_single_old
from sixteen_disjoint_short_four15 import DATA as SHORT, EQUATIONS as OLD_AXES, pair_positions
from sixteen_general_bound15 import CENTRAL, ORIGIN, before_origin, deletion_rows, hard_with_origin
from sixteen_general_bound15 import pivot_masks, pivot_masks_with_origin
from sixteen_one_triple_placements15 import occupancy_vectors
from sixteen_slim_minimum15 import deletion_orbits
from sixteen_two_slim15 import rich_through


def extended_axes():
    ext = {meet(LINES[i],LINES[j]) for i,j in combinations(RICH,2)}-{None}
    new = set()
    for i,(_,_,center,_,_) in SHORT.items():
        if i<len(LINES) or not center:
            continue
        for j in RICH:
            if (p := meet(OLD_AXES[i],LINES[j])) and len(rich_through(p))==1:
                for q in OLD:
                    line = cross(p,q)
                    if sum(not side(line,r) for r in OLD)==1:
                        new.add(line)
    new -= set(OLD_AXES)
    axes = OLD_AXES + tuple(sorted(new))
    data = SHORT.copy()
    for i in range(len(OLD_AXES),len(axes)):
        line = axes[i]
        on = tuple(j for j,p in enumerate(OLD) if not side(line,p))
        extra = tuple(sorted(p for p in ext-{ORIGIN} if not side(line,p)))
        center = not side(line,ORIGIN)
        positive = bits(j for j,p in enumerate(OLD) if side(line,p)>0)
        negative = bits(j for j,p in enumerate(OLD) if side(line,p)<0)
        data[i] = on,extra,center,positive,negative
    return axes,data


AXES,DATA = extended_axes()


@cache
def axis_groups(a,b,origin,total):
    slim = tuple(i for i in DATA if i<len(LINES))
    pencil = tuple(i for i in DATA if i>=len(LINES))
    if origin:
        center = tuple(i for i in pencil if DATA[i][2])
        other = slim if a else pencil
        pairs = {tuple(sorted((i,j))) for i,j in product(center,other) if i!=j}
    elif a:
        pairs = product(slim,pencil)
    else:
        double = tuple(i for i in pencil if len(DATA[i][1])==2)
        with_any = tuple(i for i in pencil if DATA[i][1])
        pairs = {tuple(sorted((i,j))) for i,j in product(double,with_any) if i!=j}
    result = []
    for i,j in pairs:
        if (p := meet(AXES[i],AXES[j])) is None or (p==ORIGIN and not origin):
            continue
        anchors = tuple(sorted((set(DATA[i][1]) | set(DATA[j][1]))-{p}))
        cap = 8+len(rich_through(p))+len(anchors)
        if origin and p!=ORIGIN:
            cap += 2
        if cap>=total:
            result.append(((i,j),p,anchors,cap))
    return tuple(result)


def short_options(i,dead,hard,origin):
    on,_,_,pos,neg = DATA[i]
    order = tuple(j for j in on if not dead & (1 << j))
    if not order:
        return ()
    needed = bits(j for j,p in enumerate(order) if hard & (1 << p))
    old = population(pos & ~dead)-population(neg & ~dead)
    if origin:
        entries = pivot_masks_with_origin(len(order),needed,old,4,side(AXES[i],ORIGIN),
                                         sum(map(before_origin,order)))
    else:
        entries = tuple((m,n,False) for m,n in pivot_masks(len(order),needed,old,4))
    return tuple((bits(p for j,p in enumerate(order) if m & (1 << j)),n,o)
                 for m,n,o in entries if m or n or o)


@cache
def crossing(i,j):
    p = meet(AXES[i],AXES[j])
    return p if p!=ORIGIN else None


@cache
def templates(support,shape,origin,total):
    (a,b),shared,anchors,cap = shape
    deficit = cap-total
    assert 0<=deficit<=2
    initial = (shared,ORIGIN) if origin and shared!=ORIGIN else (shared,)
    blocked = frozenset((*initial,*anchors))
    result = []
    for n in range(max(0,len(anchors)-deficit),len(anchors)+1):
        for chosen in combinations(anchors,n):
            fixed = (*initial,*chosen)
            need = {i:r-sum(not side(AXES[i],p) for p in fixed) for i,r in support}
            if min(need.values())<0:
                continue
            free = 2*(8-len(fixed))-sum(need.values())
            if not 0<=free<=deficit-len(anchors)+n:
                continue
            for movable in combinations_with_replacement(tuple(i for i,d in need.items() if d),free):
                if any(movable.count(i)>d for i,d in need.items()):
                    continue
                rest = tuple((i,d-movable.count(i)) for i,d in need.items() if d>movable.count(i))
                for other in pair_positions(rest,blocked,crossing):
                    points = tuple(sorted((*fixed,*other)))
                    if len(set(points))+free!=8:
                        continue
                    if all(sum(not side(AXES[i],p) for p in points)+movable.count(i)==r for i,r in support):
                        result.append((points,movable))
    return tuple(result)


def can_survive(old,points,movable,support):
    fixed = old+points
    if min_balance(fixed)+len(movable)<=2:
        return False
    if not movable:
        return True
    permitted = [[p for p in samples_on_line(AXES[i],OLD+points)
                  if p not in OLD_SET and p not in points and p!=ORIGIN
                  and all(side(AXES[j],p) for j,_ in support if j!=i)] for i in movable]
    if len(movable)==1:
        return any(min_balance(fixed+(p,))>=3 for p in permitted[0])
    exams = [(l,n) for l in {cross(p,q) for p,q in combinations(fixed,2)}
             if abs(n := sum(side(l,p) for p in fixed))<3+len(movable)]
    vectors = [{tuple(side(l,p) for l,_ in exams) for p in allowed} for allowed in permitted]
    return any(all(abs(d+a+b)>=3 for (_,d),a,b in zip(exams,u,v))
               for u,v in product(*vectors))


def admissible_axes(rich,slim,pencil,hard,origin,identities):
    states = rich_four_states(rich,hard,origin,identities,extra_old=4,cap=14+origin,max_four=0)
    short = short_frontiers(slim,pencil,identities)
    need = defaultdict(set)
    for (used,_,_,mask),new in states.items():
        old = hard & ~mask if identities else population(hard)-mask
        remaining = max(0,8-origin-new)
        for a,b in ((1,1),(0,2)):
            if used<=17+origin-3*a-2*b and short[a,b].get((old,origin),-1)>=remaining:
                need[a,b,used].add((old,remaining))
    return need


def main():
    counts,assignments,placements_count = (Counter() for _ in range(3))
    unresolved = []
    for dead in deletion_orbits():
        hard,ordinary = deletion_rows(dead)
        rows = rows_with_single_old(dead,ordinary)
        deleted = bits(dead)
        for origin in (False,True):
            if origin:
                hard = hard_with_origin(ordinary,((1 << len(OLD))-1)^deleted)
            rich = tuple(rich_four_roles(rows,hard,origin))
            slim,pencil = auxiliary_roles(rows,hard,origin)
            if not admissible_axes(rich,slim,pencil,hard,origin,False):
                continue
            exact = admissible_axes(rich,slim,pencil,hard,origin,True)
            if not exact:
                continue
            old = tuple(p for j,p in enumerate(OLD) if j not in dead)
            regular = tuple((i,[(r,t,m,n) for r,t,_,m,n in entries]) for i,entries in rich)
            cached = {}
            for (a,b,total),required in sorted(exact.items()):
                key = origin,a,b,total
                counts[key] += 3
                assert 0<=17+origin-3*a-2*b-total<=2
                shape_by_axes = {}
                external = []
                for shape in axis_groups(a,b,origin,total):
                    axes,p,anchors,cap = shape
                    for i in axes:
                        if i not in cached:
                            cached[i] = short_options(i,deleted,hard,origin)
                    x,y = axes
                    options = {(m | q,n+r) for (m,n,o),(q,r,pivot) in product(cached[x],cached[y])
                               if (o or pivot)==origin and any((need & ~(m | q))==0 and n+r>=missing
                                                               for need,missing in required)}
                    if options:
                        shape_by_axes[axes] = shape
                        external.append((axes,options))
                if not external:
                    continue
                for support in occupancy_vectors(regular,hard,external,total,origin,
                                                 need_rich_triple=False,external_size=4):
                    axes = tuple(i for i,r in support if r==4)
                    assignments[key] += 3
                    for points,movable in templates(support,shape_by_axes[axes],origin,total):
                        placements_count[key,len(movable)] += 3
                        if can_survive(old,points,movable,support):
                            unresolved.append((dead,support,points,movable))
    print("deletion choices",sorted(counts.items()))
    print("support vectors",sorted(assignments.items()))
    print("placement templates",sorted(placements_count.items()))
    print("unresolved",len(unresolved),unresolved[:10])
    assert not unresolved


if __name__=="__main__":
    main()
