"""Fixed configurations with one rich and one slim selected three-new line."""
from collections import Counter
from functools import cache
from itertools import combinations

from audit_low_usefulness import LINES, OLD, RICH, bits, min_balance, population, side
from sixteen_general_bound15 import ORIGIN, deletion_rows, hard_with_origin
from sixteen_general_placements15 import placements
from sixteen_one_triple15 import role_options, slim_incidences
from sixteen_one_triple_placements15 import occupancy_vectors, slim_crossing


@cache
def fixed_templates(support):
    slim, = (i for i,r in support if r==3 and i not in RICH)
    p = slim_crossing(support,slim)
    if p is None:
        return ()
    demands = []
    for i,r in support:
        r -= (not side(LINES[i],p))+(not side(LINES[i],ORIGIN))
        if r<0:
            return ()
        if r:
            demands.append((i,r))
    assert sum(r for _,r in demands)==12
    return tuple(tuple(sorted((ORIGIN,p,*other)))
                 for other in placements(tuple(demands),{ORIGIN,p}))


def main():
    coarse,exact,minima = (Counter() for _ in range(3))
    supports = 0
    for dead in combinations(range(21),5):
        hard,rows = deletion_rows(dead)
        full_five = sum(len(order)==5 for order,_ in rows.values())
        if population(hard)+8>15+2*full_five+3:
            continue
        for origin in (False,True):
            if origin:
                hard = hard_with_origin(rows,((1 << len(OLD))-1)^bits(dead))
            rich,slim = role_options(rows,hard,origin)
            if origin:
                # The off-line sign of O on the slim line is relaxed here.
                _,slim = role_options(rows,hard)
            if not any(t for _,role in rich for _,t,_,_ in role):
                continue
            cap = 15 if origin else 14
            new = 7 if origin else 8
            loose = slim_incidences(rich,slim,hard,False,cap,new,True)
            if not loose:
                continue
            coarse[origin,population(hard)] += 1
            precise = slim_incidences(rich,slim,hard,True,cap,new,True)
            if not precise:
                continue
            totals = tuple(sorted({used for _,used in precise}))
            exact[origin,population(hard),totals] += 1
            assert origin and totals==(15,)
            allowed = {i for i,_ in precise}
            extras = tuple(((i,),values) for i,values in slim if i in allowed)
            old = tuple(p for i,p in enumerate(OLD) if i not in dead)
            for support in occupancy_vectors(rich,hard,extras,cap,origin):
                supports += 1
                for fixed in fixed_templates(support):
                    assert len(fixed)==len(set(fixed))==8
                    assert all(sum(not side(LINES[i],p) for p in fixed)==r for i,r in support)
                    imbalance = min_balance(old+fixed)
                    minima[imbalance] += 1
                    assert imbalance<=2,(dead,support,fixed)
    print("coarse counts",sorted(coarse.items()))
    print("exact pivot identity counts",sorted(exact.items()))
    print("support vectors",supports)
    print("minimum imbalance counts",sorted(minima.items()))


if __name__=="__main__":
    main()
