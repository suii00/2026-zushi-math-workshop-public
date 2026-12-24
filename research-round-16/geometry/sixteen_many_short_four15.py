"""Incidence bounds for a non-rich four-axis and one to four slim triples."""
from collections import Counter, defaultdict

from audit_low_usefulness import OLD, bits, population
from sixteen_disjoint_four_census15 import auxiliary_roles
from sixteen_disjoint_rich_four15 import rich_four_roles, rich_four_states, rows_with_single_old
from sixteen_four_one_short15 import short_three
from sixteen_general_bound15 import deletion_rows, hard_with_origin
from sixteen_many_slim_rich_four15 import slim_maxima
from sixteen_slim_minimum15 import deletion_orbits


LIMIT = {(kind,k):limit for kind,row in enumerate(((11,9,8,8),(13,12,10,9)))
         for k,limit in enumerate(row,1)}


def incidence_groups(roles,small,larger,hard,origin,limits=LIMIT):
    size = population(hard)
    cap = max(limits.values())+origin
    loose = rich_four_states(roles,hard,origin,False,cap=cap,max_four=0)
    flags = tuple(any(center for _,_,center in options) for options in larger)
    possible = tuple((kind,k) for (kind,k) in limits if any(i<=limits[kind,k]+origin and
                     n+m+2*k+2>=size+8-origin and (not origin or o or flags[kind])
                     for (i,_,o,m),n in loose.items()))
    if not possible:
        return {}
    exact = rich_four_states(roles,hard,origin,True,extra_old=2+2*max(k for _,k in possible),
                             cap=cap,max_four=0)
    best = slim_maxima(small)
    result = defaultdict(set)
    for (i,_,o,m),n in exact.items():
        wanted = hard & ~m
        still_new = max(0,8-origin-n)
        for kind,k in possible:
            if i>limits[kind,k]+origin or population(wanted)+still_new>2*k+2:
                continue
            for p,q,owns in larger[kind]:
                if (not origin or o or owns) and best(wanted & ~p,k)+q>=still_new:
                    result[kind,k,i].add((wanted,still_new,o))
                    break
    return result


def main():
    counts = Counter()
    for position,dead in enumerate(deletion_orbits(),1):
        hard,old = deletion_rows(dead)
        rows = rows_with_single_old(dead,old)
        deleted = bits(dead)
        for origin in (False,True):
            if origin:
                hard = hard_with_origin(old,((1 << len(OLD))-1)^deleted)
            roles = tuple(rich_four_roles(rows,hard,origin,allow_three=True))
            larger = auxiliary_roles(rows,hard,origin)
            smaller = short_three(rows,hard,origin)
            for kind,k,i in incidence_groups(roles,smaller,larger,hard,origin):
                counts[origin,population(hard),kind,k,i] += 3
        if position%1500==0:
            print('progress',position,sorted(counts.items()),flush=True)
    print('deletion and incidence groups',sorted(counts.items()))



if __name__=='__main__':
    main()
