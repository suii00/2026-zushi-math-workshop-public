"""A short four-axis through two original old points, with up to three slim triples."""
from collections import Counter,defaultdict
from functools import cache
from itertools import product

from audit_low_usefulness import OLD,bits,population
from sixteen_disjoint_four_census15 import auxiliary_roles
from sixteen_disjoint_rich_four15 import rich_four_roles,rows_with_single_old
from sixteen_disjoint_short_four15 import known_short_options,survives
from sixteen_four_one_short15 import short_three,support_vectors
from sixteen_four_slim15 import raw_layouts
from sixteen_general_bound15 import deletion_rows,hard_with_origin
from sixteen_many_short_four15 import incidence_groups
from sixteen_one_triple_two_short15 import remaining_layouts
from sixteen_short_layouts15 import short_layouts
from sixteen_slim_minimum15 import deletion_orbits
from sixteen_two_slim15 import SLIM


@cache
def groups(origin,incidences):
    found = defaultdict(list)
    for axes in raw_groups():
        for high in axes:
            choice = tuple((i,4 if i==high else 3) for i in axes)
            for plan in short_layouts(choice,origin,incidences):
                assert plan[-1]<=8+origin
                found[axes].append((high,plan))
    return found


@cache
def raw_groups():
    return tuple(raw_layouts())


def main():
    census,selected,templates = (Counter() for _ in range(3))
    unresolved = []
    for position,dead in enumerate(deletion_orbits(),1):
        hard,original = deletion_rows(dead)
        rows = rows_with_single_old(dead,original)
        deleted = bits(dead)
        old = tuple(p for j,p in enumerate(OLD) if not deleted & (1 << j))
        for origin in (False,True):
            if origin:
                hard = hard_with_origin(original,((1 << len(OLD))-1)^deleted)
            rich = tuple(rich_four_roles(rows,hard,origin,allow_three=True))
            high = auxiliary_roles(rows,hard,origin)
            small = short_three(rows,hard,origin)
            needed = incidence_groups(rich,small,high,hard,origin,{(0,1):11,(0,2):9,(0,3):8})
            cached = {}
            for (kind,k,i),target in needed.items():
                assert kind==0 and k==3 and i>=8,(origin,dead,kind,k,i)
                key = origin,population(hard),i
                census[key] += 3
                available = groups(origin,i)
                external = defaultdict(set)
                for axes,plans in available.items():
                    for high_axis,_ in plans:
                        choices = tuple((j,4 if high_axis==j else 3) for j in axes)
                        for j,r in choices:
                            if (j,r) not in cached:
                                cached[j,r] = known_short_options(j,deleted,hard,origin,False,r)
                        for assignment in product(*(cached[j,r] for j,r in choices)):
                            mask = 0
                            for m,_ in assignment:
                                mask |= m
                            n = sum(n for _,n in assignment)
                            if any(not want & ~mask and count<=n for want,count,_ in target):
                                external[axes].add((mask,n))
                if not external:
                    continue
                for raw in set(support_vectors(rich,hard,origin,0,i,tuple(external.items()),False,3)):
                    axes = tuple(j for j,_ in raw if j in SLIM)
                    for high_axis,(base,double,blocked,cap) in available[axes]:
                        support = tuple((j,4 if j==high_axis else r) for j,r in raw)
                        selected[key] += 3
                        for fixed,movers in remaining_layouts(support,base,double,blocked,cap-i):
                            assert len(movers)<=1
                            templates[key,len(movers)] += 3
                            if survives(old,fixed,next(iter(movers),None),support,False):
                                unresolved.append((dead,support,fixed,movers))
        if position%1000==0:
            print('progress',position,'incidence cases',sum(census.values()),'placements',sum(templates.values()),flush=True)
    print('incidence census',sorted(census.items()))
    print('support vectors',sorted(selected.items()))
    print('placement templates',sorted(templates.items()))
    print('unresolved',len(unresolved),unresolved[:10])
    assert not unresolved


if __name__=='__main__':
    main()
