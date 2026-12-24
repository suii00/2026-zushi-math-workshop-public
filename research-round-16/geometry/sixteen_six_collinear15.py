"""Test a six-new axis and two outsiders with exact old-supported templates."""
from collections import Counter, defaultdict
from itertools import combinations

from audit_low_usefulness import (LINES, OLD, ON, RICH, bits, meet, min_balance,
                                  population, side)
from seven_five_collinear15 import pencils
from seven_general15 import possible_pivots
from sixteen_general_bound15 import (CENTRAL, ORIGIN, deletion_rows, pivot_masks)


def axis_hits(axis,outsiders,arms,special):
    if any(not side(LINES[axis],p) for p in outsiders):
        return
    supported = arms if special is None else (*arms,special)
    hits = {meet(LINES[axis],LINES[i]) for i in supported}
    if None not in hits:
        return tuple(sorted(hits | set(outsiders)))


def four_transversals(loci):
    for (left,la),(right,ra) in combinations(loci.items(),2):
        if left==ORIGIN or right==ORIGIN or la & ra:
            continue
        arms = tuple(sorted(la | ra))
        assert len(arms)==4
        for axis in range(len(LINES)):
            if pts := axis_hits(axis,(left,right),arms,None):
                yield arms,axis,None,pts


def short_triple(loci):
    for k,line in enumerate(LINES):
        if k in RICH:
            continue
        crossings = [(p,arms) for p,arms in loci.items() if not side(line,p)]
        assert len(crossings)<=1
        for left,la in crossings:
            assert left!=ORIGIN and len(la)==2
            for arm in RICH:
                if arm in la or not (right := meet(line,LINES[arm])) or right==left:
                    continue
                arms = tuple(sorted(la | {arm}))
                for axis in range(len(LINES)):
                    if pts := axis_hits(axis,(left,right),arms,k):
                        yield arms,axis,k,pts


def catalogue():
    origin,loci = pencils()
    assert origin==ORIGIN
    result = defaultdict(set)
    for label,group in (("four",four_transversals(loci)),("short",short_triple(loci))):
        for arms,axis,k,points in group:
            result[arms].add((label,axis,k,points))
    return {arms:tuple(sorted(layouts)) for arms,layouts in result.items()}


def old_masks(rows,hard):
    result = {r:{} for r in (2,3,6)}
    for i,(order,score) in rows.items():
        relevant = bits(j for j,p in enumerate(order) if hard & (1 << p))
        for r,table in result.items():
            if r==2 and i not in RICH:
                continue
            upper = 0
            for local,_ in pivot_masks(len(order),relevant,score,r):
                upper |= bits(p for j,p in enumerate(order) if local & (1 << j))
            if upper:
                table[i] = upper
    return result[2],result[3],result[6]


def verify_central():
    full_five = [i for i in RICH if len(ON[i])==5]
    assert len(CENTRAL)==len(full_five)==3
    assert all(i in RICH for i,line in enumerate(LINES) if not side(line,ORIGIN))
    for i in CENTRAL:
        positions = [OLD[j][0] or OLD[j][1] for j in ON[i]]
        assert len(positions)==3 and min(positions)<0<max(positions)
        assert all(meet(LINES[i],LINES[j]) is None for j in full_five)


def main():
    verify_central()
    layouts = catalogue()
    print("fixed-axis catalogue",sorted(Counter(label for options in layouts.values()
                                        for label,_,_,_ in options).items()),flush=True)
    covers,location,ceilings = (Counter() for _ in range(3))
    for dead in combinations(range(21),5):
        hard,rows = deletion_rows(dead)
        if population(hard)!=10:
            continue
        old = tuple(p for j,p in enumerate(OLD) if j not in dead)
        pair,triple,axis_masks = old_masks(rows,hard)
        for count in (3,4):
            for arms in combinations(pair,count):
                options = layouts.get(arms)
                if options is None:
                    continue
                covered = 0
                for i in arms:
                    covered |= pair[i]
                for label,axis,k,points in options:
                    on_axis = axis_masks.get(axis,0)
                    on_special = triple.get(k,0)
                    if not on_axis or (k is not None and not on_special):
                        continue
                    if hard & ~(covered | on_axis | on_special):
                        continue
                    moving = (axis,)*(8-len(points))
                    key = (label,len(moving))
                    covers[key] += 1
                    realized = possible_pivots(old,points,moving,axis,on_axis,rows[axis][1])
                    if k is not None:
                        realized |= possible_pivots(old,points,moving,k,on_special,rows[k][1])
                    for i in arms:
                        realized |= possible_pivots(old,points,moving,i,pair[i],rows[i][1])
                    if hard & ~realized:
                        continue
                    location[key] += 1
                    bound = min_balance(old+points)+len(moving)
                    ceilings[bound] += 1
                    assert bound<=2, (dead,label,axis,k,arms,points)
    for name,result in [("covers",covers),("located pivots",location),
                        ("smallest fixed-line upper bound",ceilings)]:
        print(name,sorted(result.items()))


if __name__=="__main__":
    main()
