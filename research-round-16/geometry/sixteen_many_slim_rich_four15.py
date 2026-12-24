"""Incidence bounds for a rich four-axis and three or four selected slim triples."""
import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product

from audit_low_usefulness import LINES, OLD, bits, meet, population
from sixteen_disjoint_rich_four15 import rich_four_roles, rich_four_states, rows_with_single_old
from sixteen_disjoint_short_four15 import known_short_options, survives
from sixteen_four_one_short15 import short_three, support_vectors
from sixteen_four_slim15 import placements_with_layout, raw_layouts
from sixteen_general_bound15 import deletion_rows, hard_with_origin
from sixteen_one_triple_two_short15 import remaining_layouts
from sixteen_short_layouts15 import short_layouts
from sixteen_slim_minimum15 import deletion_orbits
from sixteen_two_slim15 import SLIM, rare_crossings, rich_through


LIMIT = {3:10,4:9}


def slim_maxima(options):
    choices = defaultdict(list)
    for m,n,_ in options:
        for i in range(len(OLD)):
            if m & (1 << i):
                choices[i].append((m,n))
    best_new = max((n for _,n,_ in options),default=-100)

    @cache
    def best(needed,k):
        if not needed:
            return k*best_new
        if not k or population(needed)>2*k:
            return -100
        point = min((i for i in range(len(OLD)) if needed & (1 << i)),
                    key=lambda i:len(choices[i]))
        return max((n+best(needed & ~m,k-1) for m,n in choices[point]),default=-100)

    return best


def incidence_groups(roles,options,hard,origin):
    size = population(hard)
    loose = rich_four_states(roles,hard,origin,False,cap=10+origin,max_four=1)
    counts = tuple(k for k in LIMIT if any(t==1 and o==origin and i<=LIMIT[k]+origin
                   and n+m+2*k>=size+8-origin for (i,t,o,m),n in loose.items()))
    if not counts:
        return {}
    exact = rich_four_states(roles,hard,origin,True,extra_old=2*max(counts),cap=10+origin,max_four=1)
    best = slim_maxima(options)
    result = defaultdict(set)
    for (i,t,o,m),n in exact.items():
        if t!=1 or o!=origin:
            continue
        need = hard & ~m
        still_new = max(0,8-origin-n)
        for k in counts:
            if i<=LIMIT[k]+origin and best(need,k)>=still_new:
                result[k,i].add((need,still_new))
    return result


@cache
def three_layouts(origin):
    rare = rare_crossings()
    normal = tuple(i for i in SLIM if i not in rare)
    neighbors = {i:set() for i in normal}
    for i,j in combinations(normal,2):
        if (p := meet(LINES[i],LINES[j])) and rich_through(p):
            neighbors[i].add(j)
    candidates = set(combinations(rare,3))
    for i in normal:
        for j in neighbors[i]:
            candidates.update((i,j,k) for k in neighbors[i] & neighbors[j])
    result = {}
    for axes in candidates:
        choices = short_layouts(tuple((i,3) for i in axes),origin,10+origin)
        if choices:
            assert all(cap==10+origin for *_,cap in choices)
            result[axes] = choices
    return result


def four_layouts(origin,incidences,raw):
    return {axes:active for axes,options in raw.items()
            if (active := tuple(row for row in options if 0<=row[0]+origin-incidences<=1
                                 and (not origin or row[1])))}


def axis_options(available,deleted,hard,origin,target):
    options = {}
    for axes in available:
        selected = tuple(options.setdefault(i,known_short_options(i,deleted,hard,origin,False,3))
                         for i in axes)
        for role in product(*selected):
            combined = 0
            for m,_ in role:
                combined |= m
            n = sum(n for _,n in role)
            if any((want & ~combined)==0 and need<=n for want,need in target):
                yield axes,(combined,n)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--census-only',action='store_true')
    args = parser.parse_args()
    counts = Counter()
    geometry,total = Counter(),Counter()
    unresolved = []
    raw_four = None if args.census_only else raw_layouts()
    for position,dead in enumerate(deletion_orbits(),1):
        hard,original = deletion_rows(dead)
        rows = rows_with_single_old(dead,original)
        deleted = bits(dead)
        old = tuple(p for i,p in enumerate(OLD) if not deleted & (1 << i))
        for origin in (False,True):
            if origin:
                hard = hard_with_origin(original,((1 << len(OLD))-1)^deleted)
            roles = tuple(rich_four_roles(rows,hard,origin,allow_three=True))
            options = short_three(rows,hard,origin)
            for (k,i),target in incidence_groups(roles,options,hard,origin).items():
                key = origin,population(hard),k,i
                counts[key] += 3
                assert i==10+origin if k==3 else 8+origin<=i<=9+origin
                if args.census_only:
                    continue
                available = three_layouts(origin) if k==3 else four_layouts(origin,i,raw_four)
                external = defaultdict(set)
                for axes,choice in axis_options(available,deleted,hard,origin,target):
                    external[axes].add(choice)
                geometry[key] += 3*len(external)
                if not external:
                    continue
                for support in set(support_vectors(roles,hard,origin,1,i,
                                                   tuple(external.items()),False,3)):
                    axes = tuple(j for j,_ in support if j in SLIM)
                    for layout in available[axes]:
                        if k==3:
                            base,double,forbidden,cap = layout
                            templates = ((fixed,next(iter(moving),None))
                                         for fixed,moving in remaining_layouts(support,base,double,
                                                                               forbidden,cap-i))
                        else:
                            templates = placements_with_layout(support,layout,origin,i)
                        for fixed,mover in templates:
                            total[key,int(mover is not None)] += 3
                            if survives(old,fixed,mover,support,False):
                                unresolved.append((dead,support,fixed,mover))
        if position%1500==0:
            print('progress',position,'states',sum(counts.values()),'layouts',sum(total.values()),flush=True)
    print('deletion and incidence groups',sorted(counts.items()))
    print('short support combinations meeting coverage',sorted(geometry.items()))
    print('placement templates',sorted(total.items()))
    print('unresolved',len(unresolved),unresolved[:10])
    assert not unresolved


if __name__=='__main__':
    main()
