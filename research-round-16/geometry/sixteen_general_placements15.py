"""Exact selected-support placement bounds for sixteen old and eight new points."""
from collections import Counter
from functools import cache
from itertools import combinations

from audit_low_usefulness import (LINES, OLD, RICH, bits, meet, min_balance,
                                  population)
from sixteen_general_bound15 import (ORIGIN, deletion_rows, individual_old_limits,
                                    individual_roles, pivot_options, separate_limits)


def count_roles(rows,hard):
    for line in RICH:
        if line in rows:
            order,score = rows[line]
            relevant = bits(j for j,p in enumerate(order) if hard & (1 << p))
            yield tuple(pivot_options(len(order),relevant,score,r) for r in (1,2))


def filtered_deletions():
    for dead in combinations(range(21),5):
        hard,rows = deletion_rows(dead)
        if population(hard)!=10 or separate_limits(count_roles(rows,hard))[0]<10:
            continue
        exceptional_counts = individual_old_limits(rows,hard)
        if exceptional_counts:
            yield dead,hard,rows,exceptional_counts


def can_cover(hard,candidate):
    """Use exact old target identities and an upper count of new targets."""
    dp = {0:0}
    for options in candidate:
        nxt = {}
        for covered,n in dp.items():
            for m,more in options:
                state = covered | m
                nxt[state] = max(nxt.get(state,-1),n+more)
        dp = nxt
    return dp.get(hard,0)>=8


def support_choices(rows,hard,allowed_counts):
    lines = []
    for i,role in individual_roles(rows,hard):
        values = []
        for r in (0,1,2):
            by_r = [(m,n) for j,n,m,b in role if j==r]
            if not by_r:
                continue
            union = 0
            for m,_ in by_r:
                union |= m
            values.append((r,int(r==2 and len(rows[i][0])==5),union,
                           max(n for _,n in by_r),by_r))
        lines.append((i,values))
    lines.sort(key=lambda line: -max(b for _,b,_,_,_ in line[1]))
    suffix = [(0,0,0)]*(len(lines)+1)
    for i in reversed(range(len(lines))):
        union,n,b = suffix[i+1]
        for _,_,m,_,_ in lines[i][1]:
            union |= m
        suffix[i] = (union,n+max(v[3] for v in lines[i][1]),
                     b+max(v[1] for v in lines[i][1]))

    def visit(i,incidences,bonus,covered,new,support,options):
        rest,n,b = suffix[i]
        if incidences>16 or hard & ~(covered | rest) or new+n<8:
            return
        if not any(bonus<=t<=bonus+b for t in allowed_counts):
            return
        if i==len(lines):
            if incidences>=18-2*bonus and can_cover(hard,options):
                yield support
            return
        line,values = lines[i]
        for r,extra,mask,upper,alternative in values:
            next_support = support+((line,r),) if r else support
            next_options = options+(alternative,) if r else options
            yield from visit(i+1,incidences+r,bonus+extra,covered | mask,new+upper,
                             next_support,next_options)

    yield from visit(0,0,0,0,0,(),())


@cache
def crossing(i,j):
    p = meet(LINES[i],LINES[j])
    return p if p!=ORIGIN else None


def placements(support,unavailable=frozenset()):
    # All eight points are double incidences, determined by two selected lines.
    def visit(remaining,fixed):
        if not remaining:
            yield tuple(sorted(fixed))
            return
        neighbors = {i:tuple(j for j in remaining if j!=i and crossing(i,j)
                             and crossing(i,j) not in unavailable)
                     for i in remaining}
        if any(d>len(neighbors[i]) for i,d in remaining.items()):
            return
        i = min(remaining,key=lambda k: (len(neighbors[k]),-remaining[k]))
        for partners in combinations(neighbors[i],remaining[i]):
            added = tuple(crossing(i,j) for j in partners)
            nxt = {j:d-(j in partners) for j,d in remaining.items()
                   if j!=i and d>(j in partners)}
            yield from visit(nxt,fixed+added)

    yield from visit(dict(support),())


def main():
    deletions,roles,templates,imbalances = (Counter() for _ in range(4))
    for dead,hard,rows,counts in filtered_deletions():
        deletions[counts] += 1
        old = tuple(p for i,p in enumerate(OLD) if i not in dead)
        for support in support_choices(rows,hard,counts):
            incidences = sum(r for _,r in support)
            roles[counts,incidences] += 1
            assert incidences==16
            for fixed in placements(support):
                assert len(fixed)==len(set(fixed))==8
                templates[counts] += 1
                imbalance = min_balance(old+fixed)
                imbalances[imbalance] += 1
                assert imbalance<=2, (dead,support,fixed)
    assert deletions == {(2,):195,(3,):6}
    for name,result in [("deletions",deletions),("roles",roles),("templates",templates),
                        ("minimum imbalance",imbalances)]:
        print(name,sorted(result.items()))


if __name__=="__main__":
    main()
