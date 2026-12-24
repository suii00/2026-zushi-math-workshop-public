"""Saturated incidence and fixed templates with two selected slim triples."""
from collections import Counter
from functools import cache
from itertools import combinations, product

from audit_low_usefulness import LINES, OLD, RICH, meet, min_balance, population, side
from sixteen_general_bound15 import ORIGIN, deletion_rows
from sixteen_general_placements15 import placements
from sixteen_one_triple15 import rich_states, role_options
from sixteen_one_triple_placements15 import occupancy_vectors


SLIM = tuple(i for i in range(len(LINES)) if i not in RICH)


@cache
def rich_through(p):
    return frozenset(i for i in RICH if not side(LINES[i],p))


def rare_crossings():
    crossings = {meet(LINES[i],LINES[j]) for i,j in combinations(RICH,2)}-{None,ORIGIN}
    rare = {}
    for i in SLIM:
        hits = tuple(p for p in crossings if not side(LINES[i],p))
        assert len(hits)<=1 and side(LINES[i],ORIGIN)
        if hits:
            rare[i], = hits
    assert len(rare)==9
    return rare


def required_layouts():
    rare = rare_crossings()
    layouts = {}
    for i,j in combinations(SLIM,2):
        p = meet(LINES[i],LINES[j])
        shared_rich = rich_through(p) if p else ()
        assert len(shared_rich)<=1
        assert not shared_rich or (i not in rare and j not in rare)
        allowed = []
        if i in rare and j in rare:
            if rare[i]!=rare[j]:
                allowed.append(("disjoint",(rare[i],rare[j]),frozenset((p,))))
        if p:
            if not shared_rich and i in rare and j in rare:
                allowed.append(("shared degree 0",(p,rare[i],rare[j]),frozenset()))
        if allowed:
            layouts[i,j] = tuple(allowed)
    return layouts


def combined_options(x,y):
    return {(m | p,n+q) for (m,n),(p,q) in product(x,y)}


def coverage_sums(roles,slim,hard):
    """Possible rich totals and target requirements that can be paid at 12."""
    union_options = set()
    for (_,x),(_,y) in combinations(slim,2):
        union_options.update(combined_options(x,y))
    old_count = population(hard)
    coarse = rich_states(roles,12,False,False)
    coarse_needs = {(max(0,old_count-m),max(0,8-n)) for (_,_,m),n in coarse.items()}
    if not any(population(m)>=t and n>=q for m,n in union_options for t,q in coarse_needs):
        return set(),set()
    exact = rich_states(roles,12,False,True)
    needy = {(used,hard & ~covered,max(0,8-new)) for (used,_,covered),new in exact.items()}
    payable = {used for used,t,q in needy
               if any((t & ~m)==0 and n>=q for m,n in union_options)}
    saturated = {(m,n) for m,n in union_options
                 if any(used==12 and (t & ~m)==0 and n>=q for used,t,q in needy)}
    return payable,saturated


@cache
def realizations(support,layouts,origin=False):
    rich = {i for i,_ in support if i in RICH}
    found = []
    for label,assigned,forbidden in layouts:
        if not all(rich_through(p) <= rich for p in assigned):
            continue
        if origin:
            assigned = (ORIGIN,*assigned)
        demand = []
        for i,r in support:
            r -= sum(not side(LINES[i],p) for p in assigned)
            if r<0:
                break
            if r:
                demand.append((i,r))
        else:
            assert sum(r for _,r in demand)==2*(8-len(assigned))
            free = placements(tuple(demand),frozenset(assigned) | forbidden)
            found.extend((label,tuple(sorted((*assigned,*other)))) for other in free)
    return tuple(found)


def main():
    layouts = required_layouts()
    print("mandatory shape counts",dict(Counter(label for group in layouts.values()
                                              for label,_,_ in group)),flush=True)
    counts,roles,templates,minimum = (Counter() for _ in range(4))
    incomplete = []
    for dead in combinations(range(21),5):
        hard,rows = deletion_rows(dead)
        size = population(hard)
        full_five = sum(len(order)==5 for order,_ in rows.values())
        if size+8>12+2*full_five+4:
            continue
        rich,slim = role_options(rows,hard)
        totals,allowed = coverage_sums(rich,slim,hard)
        if not totals:
            continue
        counts[size,tuple(sorted(totals))] += 1
        if min(totals)!=12:
            incomplete.append(dead)
        options = dict(slim)
        external = []
        for pair in layouts:
            i,j = pair
            if i in options and j in options:
                good = allowed & combined_options(options[i],options[j])
                if good:
                    external.append((pair,good))
        if not external:
            continue
        old = tuple(p for j,p in enumerate(OLD) if j not in dead)
        for support in occupancy_vectors(rich,hard,external,12,False):
            pair = tuple(i for i,r in support if r==3)
            roles["all"] += 1
            for label,fixed in realizations(support,layouts[pair]):
                assert len(fixed)==len(set(fixed))==8
                assert all(sum(not side(LINES[i],p) for p in fixed)==r for i,r in support)
                templates[label] += 1
                imbalance = min_balance(old+fixed)
                minimum[label,imbalance] += 1
                assert imbalance<=2,(dead,support,fixed)
    print("incidence survivor counts",sorted(counts.items()))
    print("support vectors",dict(roles))
    print("fixed templates",dict(templates))
    print("minimum imbalance",dict(minimum))
    print("deletions with nonsaturated possibilities",len(incomplete),incomplete[:10])
    assert not incomplete


if __name__=="__main__":
    main()
