"""One-original-old four-axis, one slim triple, and further rich supports."""
from collections import Counter,defaultdict
from functools import cache
from itertools import product

from audit_low_usefulness import LINES,OLD,RICH,bits,cross,meet,population,side
from mixed_axis_sweep15 import may_pass
from sixteen_disjoint_four_census15 import auxiliary_roles
from sixteen_disjoint_rich_four15 import rich_four_roles,rows_with_single_old
from sixteen_disjoint_short_four15 import DATA,EQUATIONS,known_short_options,short_options,survives
from sixteen_four_one_short15 import short_three,support_vectors
from sixteen_general_bound15 import ORIGIN,deletion_rows,hard_with_origin
from sixteen_many_short_four15 import incidence_groups
from sixteen_one_triple_two_short15 import support_templates
from sixteen_slim_minimum15 import deletion_orbits
from sixteen_two_slim15 import SLIM,rare_crossings,rich_through


@cache
def exceptional_pencils():
    known = set(EQUATIONS)
    result = {}
    for slim,p in rare_crossings().items():
        hits = {meet(LINES[slim],LINES[r]) for r in RICH}-{None,p}
        for joint in hits:
            assert len(rich_through(joint))==1
            for i,q in enumerate(OLD):
                axis = cross(q,joint)
                if axis in known:
                    continue
                assert sum(not side(axis,p) for p in OLD)==1 and side(axis,ORIGIN)
                if axis not in result:
                    result[axis] = len(EQUATIONS)+len(result),(i,),[]
                result[axis][2].append((slim,joint))
    return result


@cache
def pencil_plans(origin,incidences):
    raw = [(j,EQUATIONS[j],data,None) for j,data in DATA.items() if j>=len(LINES)]
    if origin and incidences==12:
        for axis,(j,old,rows) in exceptional_pencils().items():
            data = (old,(),False,bits(i for i,p in enumerate(OLD) if side(axis,p)>0),
                    bits(i for i,p in enumerate(OLD) if side(axis,p)<0))
            raw.append((j,axis,data,rows))
    plans = defaultdict(list)
    lookup = {}
    rare = rare_crossings()
    for j,axis,data,exception in raw:
        _,doubles,center,_,_ = data
        bonus = len(doubles)+int(origin and center)
        if exception is None:
            if 11+origin+bonus<incidences:
                continue
            choices = (i for i in SLIM if 12+origin+bonus-(i not in rare)>=incidences)
            pairs = ((i,meet(LINES[i],axis)) for i in choices)
        else:
            pairs = iter(exception)
        for i,joint in pairs:
            for shared in ((False,True) if joint else (False,)) if exception is None else (True,):
                double = set(doubles) | set(DATA[i][1])
                if not shared:
                    double.discard(joint)
                cap = 9+shared+origin+int(origin and center)+len(double)
                if shared and not rich_through(joint):
                    cap -= 1
                if cap>=incidences:
                    base = frozenset((ORIGIN,) if origin else ()) | frozenset((joint,) if shared else ())
                    key = (i,j)
                    plans[key].append((base,tuple(sorted(double)),frozenset((joint,)),cap))
                    lookup[j] = axis,data
    return plans,lookup


def pair_roles(plans,lookup,deleted,hard,origin,target):
    variants = {False:defaultdict(set),True:defaultdict(set)}
    cache = {}
    for i,j in plans:
        if i not in cache:
            cache[i] = known_short_options(i,deleted,hard,origin,False,3)
        if not cache[i]:
            continue
        axis,data = lookup[j]
        for owns in ((False,True) if origin and data[2] else (False,)):
            if (j,owns) not in cache:
                cache[j,owns] = short_options(axis,data,deleted,hard,origin,owns)
            for (m,n),(p,q) in product(cache[i],cache[j,owns]):
                if any((not origin or o or owns) and not want & ~(m | p) and count<=n+q
                       for want,count,o in target):
                    variants[owns][i,j].add((m | p,n+q))
    return variants


def main():
    census,axis_pairs,templates = (Counter() for _ in range(3))
    unresolved = []
    for position,dead in enumerate(deletion_orbits(),1):
        hard,original = deletion_rows(dead)
        rows = rows_with_single_old(dead,original)
        deleted = bits(dead)
        old = tuple(p for i,p in enumerate(OLD) if not deleted & (1 << i))
        for origin in (False,True):
            if origin:
                hard = hard_with_origin(original,((1 << len(OLD))-1)^deleted)
            rich = tuple(rich_four_roles(rows,hard,origin,allow_three=True))
            high = auxiliary_roles(rows,hard,origin)
            small = short_three(rows,hard,origin)
            for (_,_,i),target in incidence_groups(rich,small,high,hard,origin,{(1,1):13}).items():
                assert i>=12
                key = origin,population(hard),i
                census[key] += 3
                plans,lookup = pencil_plans(origin,i)
                for owns,options in pair_roles(plans,lookup,deleted,hard,origin,target).items():
                    axis_pairs[key] += 3*len(options)
                    if not options:
                        continue
                    for raw in set(support_vectors(rich,hard,origin,0,i,tuple(options.items()),owns,3)):
                        slim,high_axis = (j for j,_ in raw if j in SLIM or j>=len(LINES))
                        support = tuple((j,4 if j==high_axis else r) for j,r in raw)
                        axis,data = lookup[high_axis]
                        extra = (high_axis,axis) if high_axis>=len(EQUATIONS) else None
                        for base,double,blocked,cap in plans[slim,high_axis]:
                            for fixed,movers,_ in support_templates(support,base,double,blocked,cap-i,False,extra):
                                templates[key,len(movers),extra is not None] += 3
                                if len(movers)==2:
                                    equations = tuple(axis if j==high_axis else EQUATIONS[j] for j in movers)
                                    tests = may_pass(old+fixed,equations[0],1,equations[1])
                                else:
                                    assert len(movers)<=1
                                    tests = survives(old,fixed,next(iter(movers),None),support,False,extra)
                                if tests:
                                    unresolved.append((dead,support,fixed,movers,extra))
        if position%500==0:
            print('progress',position,'incidence groups',sum(census.values()),'templates',sum(templates.values()),flush=True)
    print('incidence census',sorted(census.items()))
    print('axis pairs',sorted(axis_pairs.items()))
    print('placement templates',sorted(templates.items()))
    print('unresolved',len(unresolved),unresolved[:10])
    assert not unresolved


if __name__=='__main__':
    main()
