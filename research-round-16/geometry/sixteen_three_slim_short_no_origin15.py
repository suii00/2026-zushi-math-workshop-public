"""Verify the no-origin pencil catalogue for three selected slim triples."""
import argparse
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path

from audit_low_usefulness import LINES,OLD,bits,population
from sixteen_disjoint_four_census15 import auxiliary_roles
from sixteen_disjoint_rich_four15 import rich_four_roles,rows_with_single_old
from sixteen_disjoint_short_four15 import EQUATIONS,known_short_options,short_options,survives
from sixteen_four_one_short15 import short_three,support_vectors
from sixteen_general_bound15 import deletion_rows
from sixteen_many_short_four15 import incidence_groups
from sixteen_one_triple_two_short15 import support_templates
from sixteen_short_layouts15 import short_layouts
from sixteen_slim_minimum15 import deletion_orbits
from sixteen_three_slim_short_axes15 import axis_data
from sixteen_two_slim15 import SLIM


def catalogue(path):
    options = axis_data()
    plans = defaultdict(list)
    descriptors = {}
    for row in path.read_text().splitlines():
        q,a,b,c,cap = map(int,row.split())
        high,axis,data = options[q]
        group = SLIM[a],SLIM[b],SLIM[c],high
        descriptors[high] = axis,data
        extra = (high,axis,data) if high>=len(EQUATIONS) else None
        for base,double,blocked,raw_cap in short_layouts(tuple((i,4 if i==high else 3) for i in group),
                                                         False,8,extra):
            plans[group].append((base,double,blocked,min(cap,raw_cap)))
    return plans,descriptors


def local_options(plans,descriptors,deleted,hard,wanted,incidences):
    options = defaultdict(set)
    cached = {}
    for group,templates in plans.items():
        if not any(cap>=incidences for *_,cap in templates):
            continue
        for i in group:
            if i in cached:
                continue
            if i<len(LINES):
                cached[i] = known_short_options(i,deleted,hard,False,False,3)
            else:
                axis,data = descriptors[i]
                cached[i] = short_options(axis,data,deleted,hard,False,False)
        for assignment in product(*(cached[i] for i in group)):
            mask = 0
            for m,_ in assignment:
                mask |= m
            n = sum(n for _,n in assignment)
            if any(not need & ~mask and count<=n for need,count,_ in wanted):
                options[group].add((mask,n))
    return options


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('catalogue',type=Path)
    plans,descriptors = catalogue(parser.parse_args().catalogue)
    print('axis quadruples and layout patterns',len(plans),sum(map(len,plans.values())),flush=True)
    census,geometry,templates = (Counter() for _ in range(3))
    unresolved = []
    for position,dead in enumerate(deletion_orbits(),1):
        hard,original = deletion_rows(dead)
        rows = rows_with_single_old(dead,original)
        deleted = bits(dead)
        old = tuple(p for i,p in enumerate(OLD) if not deleted & (1 << i))
        roles = tuple(rich_four_roles(rows,hard,False))
        high = auxiliary_roles(rows,hard,False)
        slim = short_three(rows,hard,False)
        for (_,_,i),needed in incidence_groups(roles,slim,high,hard,False,{(1,3):10}).items():
            assert i>=8
            key = population(hard),i
            census[key] += 3
            choices = local_options(plans,descriptors,deleted,hard,needed,i)
            geometry[key] += 3*len(choices)
            if not choices:
                continue
            for raw in set(support_vectors(roles,hard,False,0,i,tuple(choices.items()),False,3)):
                group = tuple(j for j,_ in raw if j in SLIM or j>=len(LINES))
                h = group[-1]
                extra = (h,descriptors[h][0]) if h>=len(EQUATIONS) else None
                support = tuple((j,4 if j==h else r) for j,r in raw)
                for base,double,blocked,cap in plans[group]:
                    if cap<i:
                        continue
                    for fixed,movers,_ in support_templates(support,base,double,blocked,cap-i,False,extra):
                        assert len(movers)<=1
                        templates[key,len(movers)] += 3
                        if survives(old,fixed,next(iter(movers),None),support,False,extra):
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
