"""One-original-old four-axis with two selected slim triples."""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations,product

from audit_low_usefulness import LINES,OLD,RICH,bits,cross,meet,population,side
from mixed_axis_sweep15 import may_pass
from sixteen_disjoint_four_census15 import auxiliary_roles
from sixteen_disjoint_rich_four15 import rich_four_roles,rows_with_single_old
from sixteen_disjoint_short_four15 import DATA,EQUATIONS,known_short_options,short_options,survives
from sixteen_four_one_short15 import short_three,support_vectors
from sixteen_general_bound15 import ORIGIN,deletion_rows,hard_with_origin
from sixteen_many_short_four15 import incidence_groups
from sixteen_one_triple_two_short15 import support_templates
from sixteen_short_layouts15 import fresh_meet,short_layouts
from sixteen_slim_minimum15 import deletion_orbits
from sixteen_two_slim15 import SLIM,rare_crossings,rich_through


@cache
def pairs(origin,needed,bonus):
    rare = rare_crossings()
    pairs = []
    for a,b in combinations(SLIM,2):
        hits = meet(LINES[a],LINES[b])
        count = int(a in rare)+int(b in rare)
        extra = bool(not count and hits and rich_through(hits))
        if 8+origin+bonus+count+extra>=needed:
            pairs.append((a,b,hits))
    return tuple(pairs)


@cache
def rich_crossings(i):
    return frozenset(meet(LINES[i],LINES[j]) for j in RICH)-{None}


def new_axis(axis,j):
    pos,neg,on = (bits(i for i,p in enumerate(OLD) if side(axis,p)==s) for s in (1,-1,0))
    if population(on)==1:
        return j,axis,((on.bit_length()-1,),(),False,pos,neg)


@cache
def axis_plans(origin,needed):
    plans = defaultdict(list)
    by_equation = set(EQUATIONS)
    descriptors = {}
    synthetic = {}

    def record(a,b,j,axis,data,ab):
        if sum(p is not None for p in (ab,fresh_meet(LINES[a],axis),fresh_meet(LINES[b],axis)))<2:
            return
        extra = (j,axis,data) if j>=len(EQUATIONS) else None
        entries = short_layouts(((a,3),(b,3),(j,4)),origin,needed,extra)
        if entries:
            assert all(needed<=cap<=12+origin for _,_,_,cap in entries)
            plans[a,b,j].extend(entries)
            descriptors[j] = axis,data

    for j,data in DATA.items():
        if j<len(LINES):
            continue
        _,double,center,_,_ = data
        bonus = len(double)+int(origin and center)
        for a,b,p in pairs(origin,needed,bonus):
            record(a,b,j,EQUATIONS[j],data,p)
    for a,b,p in pairs(origin,needed,0):
        anchors = rich_crossings(a) | rich_crossings(b) | ({p} if p else set())
        outside = {cross(q,old) for q in anchors for old in OLD}-by_equation
        for axis in outside:
            if axis not in synthetic:
                synthetic[axis] = new_axis(axis,len(EQUATIONS)+len(synthetic))
            if value := synthetic[axis]:
                j,_,data = value
                record(a,b,j,axis,data,p)
    print('finite short-axis catalogue',origin,needed,len(plans),flush=True)
    return plans,descriptors


def role_choices(plans,descriptors,deleted,hard,origin,target):
    roles = {False:defaultdict(set),True:defaultdict(set)}
    memo = {}
    for a,b,j in plans:
        for i in (a,b):
            if i not in memo:
                memo[i] = known_short_options(i,deleted,hard,origin,False,3)
        if not memo[a] or not memo[b]:
            continue
        axis,data = descriptors[j]
        for owns in ((False,True) if origin and data[2] else (False,)):
            if (j,owns) not in memo:
                memo[j,owns] = short_options(axis,data,deleted,hard,origin,owns)
            for (m,n),(p,q),(r,s) in product(memo[a],memo[b],memo[j,owns]):
                merged = m | p | r
                value = n+q+s
                if any((not origin or o or owns) and not want & ~merged and count<=value
                       for want,count,o in target):
                    roles[owns][a,b,j].add((merged,value))
    return roles


def might_survive(old,fixed,movers,support,axis,high,extra):
    if len(movers)<=1:
        return survives(old,fixed,next(iter(movers),None),support,False,extra)
    equations = Counter(axis if i==high else EQUATIONS[i] for i in movers)
    axial,count = equations.most_common(1)[0]
    del equations[axial]
    other = tuple(equations.elements())
    assert len(other)<=2
    if not other:
        return may_pass(old+fixed,axial,count-1,axial)
    return may_pass(old+fixed,axial,count,*other)


def main():
    census,axis_counts,templates = (Counter() for _ in range(3))
    unresolved = []
    for position,dead in enumerate(deletion_orbits(),1):
        hard,ordinary = deletion_rows(dead)
        rows = rows_with_single_old(dead,ordinary)
        deleted = bits(dead)
        old = tuple(p for i,p in enumerate(OLD) if not deleted & (1 << i))
        for origin in (False,True):
            if origin:
                hard = hard_with_origin(ordinary,((1 << len(OLD))-1)^deleted)
            rich = tuple(rich_four_roles(rows,hard,origin,allow_three=True))
            high = auxiliary_roles(rows,hard,origin)
            small = short_three(rows,hard,origin)
            needed = incidence_groups(rich,small,high,hard,origin,{(1,2):12})
            for (_,_,i),target in needed.items():
                assert i>=10
                key = origin,population(hard),i
                census[key] += 3
                plans,descriptors = axis_plans(origin,i)
                for owns,roles in role_choices(plans,descriptors,deleted,hard,origin,target).items():
                    axis_counts[key] += 3*len(roles)
                    if not roles:
                        continue
                    for raw in set(support_vectors(rich,hard,origin,0,i,tuple(roles.items()),owns,3)):
                        a,b,h = (j for j,_ in raw if j in SLIM or j>=len(LINES))
                        support = tuple((j,4 if j==h else r) for j,r in raw)
                        axis,_ = descriptors[h]
                        extra = (h,axis) if h>=len(EQUATIONS) else None
                        for base,double,blocked,cap in plans[a,b,h]:
                            for fixed,moving,_ in support_templates(support,base,double,blocked,cap-i,False,extra):
                                templates[key,len(moving),extra is not None] += 3
                                if might_survive(old,fixed,moving,support,axis,h,extra):
                                    unresolved.append((dead,support,fixed,moving,extra))
        if position%250==0:
            print('progress',position,'states',sum(census.values()),'templates',sum(templates.values()),flush=True)
    print('incidence census',sorted(census.items()))
    print('axis choices',sorted(axis_counts.items()))
    print('placement templates',sorted(templates.items()))
    print('unresolved',len(unresolved),unresolved[:10])
    assert not unresolved


if __name__=='__main__':
    main()
