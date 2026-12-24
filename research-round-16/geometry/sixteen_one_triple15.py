"""Target coverage when at most one selected rotation line has three new points."""
from collections import Counter, defaultdict
from itertools import combinations

from audit_low_usefulness import LINES, OLD, ON, RICH, bits, meet, population, side
from sixteen_general_bound15 import (CENTRAL, ORIGIN, ORIGIN_SIDES, before_origin,
                                    deletion_rows, hard_with_origin, pivot_masks,
                                    pivot_masks_with_origin)


def remap(order,local):
    return bits(p for j,p in enumerate(order) if local & (1 << j))


def role_options(rows,hard,origin_present=False):
    rich = []
    slim = []
    for i in range(len(LINES)):
        central = origin_present and i in CENTRAL
        if i not in rows:
            if central:
                rich.append((i,((1,False,0,0),)))
            continue
        order,score = rows[i]
        s = len(order)
        relevant = bits(j for j,p in enumerate(order) if hard & (1 << p))
        if i not in RICH:
            assert s==2
            if not origin_present:
                options = tuple((remap(order,m),n) for m,n in pivot_masks(s,relevant,score,3)
                                if m or n)
                if options:
                    slim.append((i,options))
            continue
        role = [(int(central),False,0,0)]
        for r in (1,2,3):
            if origin_present:
                if r==3 and not central:
                    continue
                options = [(m,n) for m,n,o in pivot_masks_with_origin(
                    s,relevant,score,r,ORIGIN_SIDES[i],sum(map(before_origin,order)))
                           if o == (r==3)]
            else:
                options = pivot_masks(s,relevant,score,r)
            for m,n in options:
                if m or n or (r==3 and origin_present):
                    role.append((r,r==3,remap(order,m),n))
        if len(role)>1 or central:
            rich.append((i,role))
    return rich,slim


def rich_states(roles,cap,allow_triple,identities):
    """For each old coverage state, retain the maximum other-new capacity."""
    dp = {(0,False,0):0}
    for _,role in roles:
        options = [(r,t,m if identities else population(m),n) for r,t,m,n in role
                   if allow_triple or not t]
        nxt = {}
        for (used,chosen,covered),new in dp.items():
            for r,t,m,n in options:
                if used+r>cap or (chosen and t):
                    continue
                old = covered | m if identities else covered+m
                state = used+r,chosen or t,old
                nxt[state] = max(nxt.get(state,-1),new+n)
        dp = nxt
    return dp


def rich_incidences(roles,hard,origin_present,identities):
    cap = 17 if origin_present else 16
    new = 7 if origin_present else 8
    dp = rich_states(roles,cap,True,identities)
    size = population(hard)
    return tuple(sorted({used for (used,t,covered),n in dp.items() if t and n>=new
                         and (covered==hard if identities else covered>=size)}))


def slim_incidences(roles,slim,hard,identities,cap=14,target_new=8,rich_triple=False):
    dp = rich_states(roles,cap,rich_triple,identities)
    sufficient = defaultdict(set)
    for i,options in slim:
        for mask,n in options:
            if identities:
                missing = [0,mask,*[1 << j for j in range(len(OLD)) if mask & (1 << j)]]
            else:
                missing = range(population(mask)+1)
            for m in missing:
                for need in range(n+1):
                    sufficient[m,need].add(i)
    possible = set()
    size = population(hard)
    for (used,chosen,covered),new in dp.items():
        if chosen!=rich_triple:
            continue
        missing = hard & ~covered if identities else max(0,size-covered)
        for i in sufficient.get((missing,max(0,target_new-new)),()):
            possible.add((i,used))
    return tuple(sorted(possible))


def main():
    assert all(i in CENTRAL for i,line in enumerate(LINES) if not side(line,ORIGIN))
    crossings = {meet(LINES[i],LINES[j]) for i,j in combinations(RICH,2)}-{None}
    assert all(sum(not side(line,p) for p in crossings)<=1
               for i,line in enumerate(LINES) if i not in RICH)
    for i in CENTRAL:
        coordinate = [OLD[j][0] or OLD[j][1] for j in ON[i]]
        assert len(coordinate)==3 and min(coordinate)<0<max(coordinate)
    abstract, precise, by_size = (Counter() for _ in range(3))
    for dead in combinations(range(21),5):
        hard,rows = deletion_rows(dead)
        size = population(hard)
        by_size[size] += 1
        full_five = sum(len(order)==5 for order,_ in rows.values())
        if size+8 > 17+2*full_five+1:
            continue
        rich,slim = role_options(rows,hard)
        if (totals := rich_incidences(rich,hard,False,False)):
            abstract["rich, no origin",size] += 1
            possible = rich_incidences(rich,hard,False,True)
            if possible:
                precise["rich, no origin",size,possible] += 1
        if size+8 <= 14+2*full_five+2 and slim_incidences(rich,slim,hard,False):
            abstract["slim",size] += 1
            possible = slim_incidences(rich,slim,hard,True)
            if possible:
                precise["slim",size,tuple(sorted({used for _,used in possible}))] += 1
        kept = ((1 << 21)-1)^bits(dead)
        origin_hard = hard_with_origin(rows,kept)
        if population(origin_hard)+8 <= 17+2*full_five+1:
            rich,_ = role_options(rows,origin_hard,True)
            if rich_incidences(rich,origin_hard,True,False):
                abstract["rich, origin",population(origin_hard)] += 1
                possible = rich_incidences(rich,origin_hard,True,True)
                if possible:
                    precise["rich, origin",population(origin_hard),possible] += 1
    print("deletions by number of hard pivots",sorted(by_size.items()))
    print("passing separate old/new counts",sorted(abstract.items()))
    print("passing exact old pivot identities",sorted(precise.items()))


if __name__=="__main__":
    main()
