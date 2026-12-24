"""A short four-axis with exactly three slim triple supports, adding the origin."""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations,product

from audit_low_usefulness import LINES,OLD,bits,meet,population
from sixteen_disjoint_four_census15 import auxiliary_roles
from sixteen_disjoint_rich_four15 import rich_four_roles,rows_with_single_old
from sixteen_disjoint_short_four15 import DATA,EQUATIONS,known_short_options
from sixteen_four_one_short15 import short_three,support_vectors
from sixteen_general_bound15 import deletion_rows,hard_with_origin
from sixteen_many_short_four15 import incidence_groups
from sixteen_one_triple_two_short15 import support_templates
from sixteen_short_layouts15 import fresh_meet,short_layouts
from sixteen_slim_minimum15 import deletion_orbits
from sixteen_two_slim15 import SLIM,rare_crossings,rich_through
from sixteen_two_slim_short_four15 import might_survive


@cache
def slim_triples():
    rare = rare_crossings()
    normal = tuple(i for i in SLIM if i not in rare)
    triplets = {tuple(sorted((a,b,c))) for a in rare for b,c in combinations(SLIM,2) if a not in (b,c)}
    through = defaultdict(set)
    for a,b in combinations(normal,2):
        if q := meet(LINES[a],LINES[b]):
            through[q].update((a,b))
            if rich_through(q):
                triplets.update(tuple(sorted((a,b,j))) for j in normal if j not in (a,b))
    for axes in through.values():
        triplets.update(combinations(sorted(axes),3))
    return tuple(sorted(triplets))


@cache
def axials():
    result = defaultdict(list)
    centers = tuple(i for i,data in DATA.items() if i>=len(LINES) and data[2])
    for axes in slim_triples():
        before = tuple((i,3) for i in axes)
        if not short_layouts(before,True,9):
            continue
        for high in centers:
            if sum(fresh_meet(EQUATIONS[high],LINES[i]) is not None for i in axes)<2:
                continue
            for plan in short_layouts((*before,(high,4)),True,9):
                result[(*axes,high)].append(plan)
    return result


def local_options(plans,deleted,hard,wanted,incidences):
    options = defaultdict(set)
    cached = {}
    for group,templates in plans.items():
        if not any(cap>=incidences for *_,cap in templates):
            continue
        for i in group:
            if i not in cached:
                is_high = i>=len(LINES)
                cached[i] = known_short_options(i,deleted,hard,True,is_high,4 if is_high else 3)
        for assignment in product(*(cached[i] for i in group)):
            mask = 0
            for m,_ in assignment:
                mask |= m
            n = sum(n for _,n in assignment)
            if any(not need & ~mask and count<=n for need,count,_ in wanted):
                options[group].add((mask,n))
    return options


def main():
    plans = axials()
    print('axis quadruples and layout patterns',len(plans),sum(map(len,plans.values())),flush=True)
    census,geometry,templates = (Counter() for _ in range(3))
    unresolved = []
    for position,dead in enumerate(deletion_orbits(),1):
        _,original = deletion_rows(dead)
        rows = rows_with_single_old(dead,original)
        deleted = bits(dead)
        hard = hard_with_origin(original,((1 << len(OLD))-1)^deleted)
        old = tuple(p for i,p in enumerate(OLD) if not deleted & (1 << i))
        roles = tuple(rich_four_roles(rows,hard,True))
        high = auxiliary_roles(rows,hard,True)
        slim = short_three(rows,hard,True)
        for (_,_,i),needed in incidence_groups(roles,slim,high,hard,True,{(1,3):10}).items():
            assert i>=9
            key = population(hard),i
            census[key] += 3
            choices = local_options(plans,deleted,hard,needed,i)
            geometry[key] += 3*len(choices)
            if not choices:
                continue
            for raw in set(support_vectors(roles,hard,True,0,i,tuple(choices.items()),True,3)):
                group = tuple(j for j,_ in raw if j in SLIM or j>=len(LINES))
                h = group[-1]
                support = tuple((j,4 if j==h else r) for j,r in raw)
                for base,double,blocked,cap in plans[group]:
                    if cap<i:
                        continue
                    for fixed,movers,_ in support_templates(support,base,double,blocked,cap-i,False):
                        templates[key,len(movers)] += 3
                        if might_survive(old,fixed,movers,support,EQUATIONS[h],h,None):
                            unresolved.append((dead,support,fixed,movers))
        if position%1000==0:
            print('progress',position,'census',sum(census.values()),'layouts',sum(templates.values()),flush=True)
    print('incidence census',sorted(census.items()))
    print('axis choices',sorted(geometry.items()))
    print('placement templates',sorted(templates.items()))
    print('unresolved',len(unresolved),unresolved[:10])
    assert not unresolved


if __name__=='__main__':
    main()
