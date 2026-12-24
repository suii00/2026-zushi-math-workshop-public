"""Count target capacity when all selected lines are rich and at most triple-new."""
from collections import Counter
from itertools import combinations

from audit_low_usefulness import OLD, RICH, bits, population
from sixteen_general_bound15 import (CENTRAL, ORIGIN_SIDES, before_origin,
                                    deletion_rows, hard_with_origin, pivot_masks,
                                    pivot_masks_with_origin)


def rich_role_records(rows,hard,origin):
    for i in RICH:
        central = origin and i in CENTRAL
        role = [(int(central),0,False,0,0)]
        if i in rows:
            order,score = rows[i]
            s = len(order)
            relevant = bits(j for j,p in enumerate(order) if hard & (1 << p))
            for r in (1,2,3):
                if origin:
                    values = pivot_masks_with_origin(s,relevant,score,r,ORIGIN_SIDES[i],
                                                     sum(map(before_origin,order)))
                else:
                    values = tuple((a,b,False) for a,b in pivot_masks(s,relevant,score,r))
                for mask,b,center in values:
                    assert not center or (central and r==3)
                    if mask or b or center:
                        m = bits(p for j,p in enumerate(order) if mask & (1 << j))
                        role.append((r,int(r==3),center,m,b))
        if len(role)>1 or central:
            yield i,role


def rich_roles(rows,hard,origin):
    for _,entries in rich_role_records(rows,hard,origin):
        yield {(r,t,center,population(m),n) for r,t,center,m,n in entries}


def possible_triple_counts(roles,hard_size,origin,max_triples):
    cap,new_needed = (17,7) if origin else (16,8)
    # At a fixed count of used incidences, selected triples, covered old
    # targets and eligibility of O, retain the largest new count.
    dp = {(0,0,False,0):0}
    for role in roles:
        nxt = {}
        for (used,triples,center,old),new in dp.items():
            for r,t,at_origin,a,b in role:
                if used+r>cap or triples+t>max_triples:
                    continue
                state = used+r,triples+t,center or at_origin,min(hard_size,old+a)
                nxt[state] = max(nxt.get(state,-1),new+b)
        dp = nxt
    return {t for (_,t,center,old),new in dp.items()
            if center==origin and old==hard_size and new>=new_needed}


def main():
    tests,passes = Counter(),Counter()
    max_triples = 5
    for dead in combinations(range(21),5):
        hard,rows = deletion_rows(dead)
        full_five = sum(len(order)==5 for order,_ in rows.values())
        if population(hard)+8>17+2*full_five+max_triples:
            continue
        for origin in (False,True):
            if origin:
                hard = hard_with_origin(rows,((1 << len(OLD))-1)^bits(dead))
            roles = tuple(rich_roles(rows,hard,origin))
            if origin and not any(center for role in roles for _,_,center,_,_ in role):
                continue
            tests[origin] += 1
            for t in possible_triple_counts(roles,population(hard),origin,max_triples):
                passes[origin,t] += 1
    print("tested deletion and origin choices",sorted(tests.items()))
    print("passing loose old/new counts by origin and selected triple count",sorted(passes.items()))
    assert set(passes)<={(False,0),(True,1)}


if __name__=="__main__":
    main()
