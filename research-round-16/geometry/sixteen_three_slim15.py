"""Fixed configurations with three selected slim triples."""
from collections import Counter
from functools import cache
from itertools import combinations, product

from audit_low_usefulness import LINES, OLD, meet, min_balance, population, side
from sixteen_general_bound15 import deletion_rows
from sixteen_one_triple15 import rich_states, role_options
from sixteen_one_triple_placements15 import occupancy_vectors
from sixteen_two_slim15 import SLIM, rare_crossings, realizations, rich_through


def required_layouts():
    rare = rare_crossings()
    normal = set(SLIM)-set(rare)
    layouts = {}
    for axes in combinations(rare,3):
        shared = tuple(p for i,j in combinations(axes,2)
                       if (p := meet(LINES[i],LINES[j])))
        assert len(shared)==len(set(shared)) and all(not rich_through(p) for p in shared)
        common = tuple(rare[i] for i in axes)
        options = [("three rare",tuple(sorted((*common,*take))),frozenset(shared)-set(take))
                   for k in range(1,len(shared)+1) for take in combinations(shared,k)]
        if options:
            layouts[axes] = tuple(options)
    for a,b in combinations(rare,2):
        if p := meet(LINES[a],LINES[b]):
            assert all(side(LINES[i],p) for i in normal)
    neighbors = {i:{} for i in normal}
    for i,j in combinations(sorted(normal),2):
        if (p := meet(LINES[i],LINES[j])) and len(rich_through(p))==1:
            neighbors[i][j] = p
    for i,adjacent in neighbors.items():
        for j,p in adjacent.items():
            for k in adjacent.keys() & neighbors[j].keys():
                triple = {p,adjacent[k],neighbors[j][k]}
                if len(triple)==3:
                    layouts[i,j,k] = (("no rare",tuple(sorted(triple)),frozenset()),)
    return layouts


def possible_totals(roles,slim,hard,origin=False):
    if len(slim)<3:
        return set()
    s = population(hard)
    cap,target = (11,7) if origin else (10,8)
    coarse = rich_states(roles,cap,origin,False)
    if not any(t==origin and n+6-max(0,s-m)>=target for (_,t,m),n in coarse.items()):
        return set()
    union_masks = []
    for _,options in slim:
        union = 0
        for mask,_ in options:
            union |= mask
        assert population(union)<=2
        if union:
            union_masks.append(union)
    index = {i:tuple(m for m in union_masks if m & (1 << i))
             for i in range(len(OLD)) if hard & (1 << i)}

    @cache
    def covers(need,k):
        if not need:
            return True
        if k==0 or population(need)>2*k:
            return False
        i = min((i for i in index if need & (1 << i)),key=lambda i:len(index[i]))
        return any(covers(need & ~m,k-1) for m in index[i])

    precise = rich_states(roles,cap,origin,True)
    totals = set()
    for (used,t,m),n in precise.items():
        need = hard & ~m
        if t==origin and n+6-population(need)>=target and covers(need,3):
            totals.add(used)
    return totals


def main():
    layouts = required_layouts()
    print("raw anchored templates",dict(Counter(label for options in layouts.values()
                                               for label,_,_ in options)),flush=True)
    counts,roles,templates,minima = (Counter() for _ in range(4))
    for dead in combinations(range(21),5):
        hard,rows = deletion_rows(dead)
        size = population(hard)
        full_five = sum(len(order)==5 for order,_ in rows.values())
        if size+8>10+2*full_five+6:
            continue
        rich,slim = role_options(rows,hard)
        if not (totals := possible_totals(rich,slim,hard)):
            continue
        assert totals=={10}
        counts[size] += 1
        options = dict(slim)
        external = []
        for axes in layouts:
            if all(i in options for i in axes):
                a,b,c = axes
                combined = {(m | p | q,n+r+s) for (m,n),(p,r),(q,s) in
                            product(options[a],options[b],options[c])}
                external.append((axes,combined))
        if not external:
            continue
        old = tuple(p for j,p in enumerate(OLD) if j not in dead)
        for support in occupancy_vectors(rich,hard,external,10,False):
            axes = tuple(i for i,r in support if r==3)
            roles["all"] += 1
            for label,fixed in realizations(support,layouts[axes]):
                assert len(fixed)==len(set(fixed))==8
                assert all(sum(not side(LINES[i],p) for p in fixed)==r for i,r in support)
                templates[label] += 1
                imbalance = min_balance(old+fixed)
                minima[label,imbalance] += 1
                assert imbalance<=2,(dead,support,fixed)
    print("deletion choices at ten rich incidences",sorted(counts.items()))
    print("support vectors",dict(roles))
    print("fixed templates",dict(templates))
    print("minimum imbalance counts",sorted(minima.items()))


if __name__=="__main__":
    main()
