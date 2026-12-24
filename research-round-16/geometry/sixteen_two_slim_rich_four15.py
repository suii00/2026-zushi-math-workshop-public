"""One rich four-axis, exactly two slim triples, and any further rich supports."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product

from audit_low_usefulness import OLD, bits, meet, population
from sixteen_disjoint_rich_four15 import rich_four_roles, rich_four_states, rows_with_single_old
from sixteen_disjoint_short_four15 import DATA, EQUATIONS, known_short_options, survives
from sixteen_four_one_short15 import short_three, support_vectors
from sixteen_general_bound15 import deletion_rows, hard_with_origin
from sixteen_one_triple_two_short15 import layout
from sixteen_slim_minimum15 import deletion_orbits
from sixteen_two_slim15 import SLIM, rich_through


@cache
def slim_pairs(origin,incidences):
    groups = []
    for i,j in combinations(SLIM,2):
        joint = meet(EQUATIONS[i],EQUATIONS[j])
        for shared in (False,True) if joint else (False,):
            double = set(DATA[i][1]) | set(DATA[j][1])
            if not shared:
                double.discard(joint)
            cap = 10+shared+origin+len(double)
            if shared and not rich_through(joint):
                cap -= 1
            assert cap<=12+origin
            if cap>=incidences:
                groups.append(((i,j),joint,shared,tuple(sorted(double)),cap))
    return tuple(groups)


def frontier(rows,hard,origin):
    one = short_three(rows,hard,origin)
    combined = {}
    for (m,n,_),(p,q,_) in product(one,repeat=2):
        key = m | p
        combined[key] = max(combined.get(key,-1),n+q)
    return combined


def requirements(states,external,hard,origin,exact):
    result = defaultdict(set)
    for (u,t,central,covered),new in states.items():
        if t!=1 or central!=origin:
            continue
        want = (hard & ~covered) if exact else population(hard)-covered
        n = max(0,8-origin-new)
        if any(q>=n and ((want & ~p)==0 if exact else population(p)>=want) for p,q in external.items()):
            result[u].add((want,n,central))
    return result


def main():
    census,axis_pairs,choices,shapes = (Counter() for _ in range(4))
    unresolved = []
    for position,dead in enumerate(deletion_orbits(),1):
        hard,ordinary = deletion_rows(dead)
        rows = rows_with_single_old(dead,ordinary)
        deleted = bits(dead)
        old = tuple(p for i,p in enumerate(OLD) if not deleted & (1 << i))
        for origin in (False,True):
            if origin:
                hard = hard_with_origin(ordinary,((1 << len(OLD))-1)^deleted)
            roles = tuple(rich_four_roles(rows,hard,origin,allow_three=True))
            external = frontier(rows,hard,origin)
            loose = rich_four_states(roles,hard,origin,False,cap=12+origin,max_four=1)
            if not requirements(loose,external,hard,origin,False):
                continue
            exact = rich_four_states(roles,hard,origin,True,extra_old=4,cap=12+origin,max_four=1)
            needed = requirements(exact,external,hard,origin,True)
            cache = {}
            for incidences,target in needed.items():
                key = origin,population(hard),incidences
                census[key] += 3
                assert 0<=12+origin-incidences<=1
                ext = defaultdict(set)
                plans = defaultdict(list)
                for (i,j),joint,shared,double,cap in slim_pairs(origin,incidences):
                    for k in (i,j):
                        if k not in cache:
                            cache[k] = known_short_options(k,deleted,hard,origin,False,3)
                    for (m,n),(p,q) in product(cache[i],cache[j]):
                        if any((want & ~(m | p))==0 and n+q>=count for want,count,_ in target):
                            ext[i,j].add((m | p,n+q))
                    if (i,j) in ext:
                        plans[i,j].append((joint,shared,double,cap))
                axis_pairs[key] += 3*len(plans)
                if not ext:
                    continue
                for support in set(support_vectors(roles,hard,origin,1,incidences,
                                                   tuple(ext.items()),False,3)):
                    pair = tuple(i for i,_ in support if i in DATA)
                    choices[key] += 3
                    for joint,shared,double,cap in plans[pair]:
                        for fixed,moving in layout(support,joint,shared,double,cap,origin,incidences):
                            shapes[key,len(moving)] += 3
                            assert len(moving)<=1
                            if survives(old,fixed,next(iter(moving),None),support,False):
                                unresolved.append((dead,support,fixed,moving))
        if position%1500==0:
            print('progress',position,'census',sum(census.values()),'layouts',sum(shapes.values()),flush=True)
    print('incidence census',sorted(census.items()))
    print('pairs meeting old/new target coverage',sorted(axis_pairs.items()))
    print('support vectors',sorted(choices.items()))
    print('placement templates',sorted(shapes.items()))
    print('unresolved',len(unresolved),unresolved[:10])
    assert not unresolved


if __name__=='__main__':
    main()
