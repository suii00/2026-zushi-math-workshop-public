"""One selected slim triple, a non-rich four-axis and otherwise rich pairs."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product

from audit_low_usefulness import LINES, OLD, bits, meet, population, side
from mixed_axis_sweep15 import may_pass
from sixteen_disjoint_four_census15 import auxiliary_roles
from sixteen_disjoint_rich_four15 import rich_four_roles, rich_four_states, rows_with_single_old
from sixteen_disjoint_short_four15 import DATA, EQUATIONS, known_short_options, pair_positions, survives
from sixteen_four_one_short15 import crossing, short_three
from sixteen_general_bound15 import ORIGIN, deletion_rows, hard_with_origin
from sixteen_one_triple_placements15 import occupancy_vectors
from sixteen_slim_minimum15 import deletion_orbits
from sixteen_two_slim15 import rich_through


def outside_capacities(small,big,origin):
    # The origin cannot use any of the selected rich lines: their sizes are at most two.
    return tuple({(m | p,n+q) for (m,n,_),(p,q,o) in product(small,choices) if o==origin}
                 for choices in big)


def requirement(states,extra,hard,origin,exact):
    groups = defaultdict(set)
    for (i,_,_,mask),n in states.items():
        want = (hard & ~mask) if exact else population(hard)-mask
        for k,choices in enumerate(extra):
            if i>(13+origin if k else 11) or (origin and not k):
                continue
            candidates = ((p,q) for p,q in choices if (want & ~p)==0) if exact else (
                (p,q) for p,q in choices if population(p)>=want)
            if any(n+q>=8-origin for _,q in candidates):
                groups[k,i].add((want,max(0,8-origin-n)))
    return groups


@cache
def axis_pairs(origin,incidences):
    groups = []
    slim = tuple(i for i in DATA if i<len(LINES))
    for j,(_,double_q,center,_,_) in DATA.items():
        if j<len(LINES) or (origin and not center) or (not origin and not double_q):
            continue
        for i in slim:
            joint = meet(EQUATIONS[i],EQUATIONS[j])
            for shared in (False,True) if joint else (False,):
                double = set(DATA[i][1]) | set(double_q)
                if not shared:
                    double.discard(joint)
                cap = 9+shared+2*origin+len(double)
                if shared and not rich_through(joint):
                    cap -= 1
                if cap>=incidences:
                    groups.append(((i,j),joint,shared,tuple(sorted(double)),cap))
    return tuple(groups)


@cache
def layout(support,joint,shared,double,cap,origin,incidences):
    base = frozenset((ORIGIN,) if origin else ()) | frozenset((joint,) if shared else ())
    return remaining_layouts(support,base,double,frozenset((joint,)),cap-incidences)


@cache
def remaining_layouts(support,base,double,forbidden,deficit):
    return {(fixed,moving) for fixed,moving,_ in support_templates(support,base,double,forbidden,deficit,False)}


@cache
def support_templates(support,base,double,forbidden,deficit,allow_free,extra=None):
    def equation(i):
        return extra[1] if extra and i==extra[0] else EQUATIONS[i]

    def intersection(i,j):
        p = meet(equation(i),equation(j))
        return p if p!=ORIGIN else None

    remaining = tuple(p for p in double if p not in base)
    placements = set()
    for n in range(max(0,len(remaining)-deficit),len(remaining)+1):
        for anchors in combinations(remaining,n):
            fixed = tuple(sorted((*base,*anchors)))
            counts = {i:r-sum(not side(equation(i),q) for q in fixed) for i,r in support}
            if min(counts.values())<0:
                continue
            shortage = 2*(8-len(fixed))-sum(counts.values())
            if not 0<=shortage<=deficit-(len(remaining)-n):
                continue
            for free in range(1+shortage//2 if allow_free else 1):
                movers = shortage-2*free
                for loose in combinations_with_replacement((i for i,d in counts.items() if d),movers):
                    multiplicity = Counter(loose)
                    if any(n>counts[i] for i,n in multiplicity.items()):
                        continue
                    rest = tuple((i,d-multiplicity[i]) for i,d in counts.items() if d>multiplicity[i])
                    for pairs in pair_positions(rest,base | frozenset(double) | forbidden,
                                                intersection if extra else crossing):
                        points = tuple(sorted((*fixed,*pairs)))
                        if len(set(points))+movers+free!=8:
                            continue
                        if all(sum(not side(equation(i),p) for p in points)+multiplicity[i]==r
                               for i,r in support):
                            placements.add((points,loose,free))
    return placements


def main():
    census,geometry,shapes = (Counter() for _ in range(3))
    unresolved = []
    for position,dead in enumerate(deletion_orbits(),1):
        hard,ordinary = deletion_rows(dead)
        rows = rows_with_single_old(dead,ordinary)
        old = tuple(p for i,p in enumerate(OLD) if i not in dead)
        deleted = bits(dead)
        for origin in (False,True):
            if origin:
                hard = hard_with_origin(ordinary,((1 << len(OLD))-1)^deleted)
            roles = tuple(rich_four_roles(rows,hard,origin))
            extra = outside_capacities(short_three(rows,hard,origin),
                                       auxiliary_roles(rows,hard,origin),origin)
            loose = rich_four_states(roles,hard,origin,False,cap=13+origin,max_four=0)
            if not requirement(loose,extra,hard,origin,False):
                continue
            exact = rich_four_states(roles,hard,origin,True,extra_old=4,cap=13+origin,max_four=0)
            needed = requirement(exact,extra,hard,origin,True)
            assert all(k and i>=12 for k,i in needed)
            if not needed:
                continue
            rich = tuple((i,[(u,0,m,n) for u,t,_,m,n in values if not t]) for i,values in roles)
            cache = {}
            for (_,incidences),target in needed.items():
                key = origin,population(hard),incidences
                census[key] += 3
                ext = defaultdict(set)
                plans = defaultdict(list)
                for (i,j),joint,shared,double,cap in axis_pairs(origin,incidences):
                    for k,r,center in ((i,3,False),(j,4,origin)):
                        if k not in cache:
                            cache[k] = known_short_options(k,deleted,hard,origin,center,r)
                    for (m,n),(p,q) in product(cache[i],cache[j]):
                        if any((want & ~(m | p))==0 and n+q>=count for want,count in target):
                            ext[i,j].add((m | p,n+q))
                    if (i,j) in ext:
                        plans[i,j].append((joint,shared,double,cap))
                geometry[key] += 3*len(plans)
                if not ext:
                    continue
                for raw in set(occupancy_vectors(rich,hard,tuple(ext.items()),incidences,origin,
                                                 need_rich_triple=0)):
                    slim,extra_axis = (i for i,_ in raw if i in DATA)
                    support = tuple((i,4 if i==extra_axis else r) for i,r in raw)
                    for joint,shared,double,cap in plans[slim,extra_axis]:
                        for fixed,moving in layout(support,joint,shared,double,cap,origin,incidences):
                            shapes[key,len(moving)] += 3
                            if len(moving)==2:
                                passes = may_pass(old+fixed,EQUATIONS[moving[0]],1,EQUATIONS[moving[1]])
                            else:
                                passes = survives(old,fixed,next(iter(moving),None),support,False)
                            if passes:
                                unresolved.append((dead,support,fixed,moving))
        if position%1000==0:
            print('progress',position,'census',sum(census.values()),'layouts',sum(shapes.values()),flush=True)
    print('incidence census',sorted(census.items()))
    print('pairs meeting old/new target coverage',sorted(geometry.items()))
    print('placement templates',sorted(shapes.items()))
    print('unresolved',len(unresolved),unresolved[:10])
    assert not unresolved


if __name__=='__main__':
    main()
