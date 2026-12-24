"""Independent affine sweep of all carriers and monotone ranks for Table 3."""
import argparse
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations,groupby

from audit_low_usefulness import OLD
from audit_sharpness15 import affine,equation,evaluate
from audit_sixteen_general15 import intersection


def sign(t):
    return (t>0)-(t<0)


def mids(values):
    values = sorted(values)
    if not values:
        return (Fraction(0),)
    return (values[0]-1,*values,*((a+b)/2 for a,b in zip(values,values[1:])),values[-1]+1)


def sections(values):
    groups = [(u,sum(1 << i for _,i in row)) for u,row in groupby(sorted(values),key=lambda row:row[0])]
    first = groups[0][0]
    yield first-1,0,0
    negative = 0
    for j,(u,ties) in enumerate(groups):
        yield u,negative,ties
        negative |= ties
        next_x = groups[j+1][0] if j+1<len(groups) else u+2
        yield (u+next_x)/2,negative,0


def carriers(finite,rich):
    slope = {Fraction(y-v,x-u) for (x,y),(u,v) in combinations(finite,2) if x!=u}
    slope.update(Fraction(-a,b) for a,b,_ in rich if b)
    seen = set()
    for m in mids(slope):
        directions = tuple(sign(a+b*m) for a,b,_ in rich)
        for k,negative,zero in sections((y-m*x,i) for i,(x,y) in enumerate(finite)):
            state = directions,negative,zero
            if state not in seen:
                seen.add(state)
                yield (-m,Fraction(1),-k),(1,m)
    for k,_,_ in sections((x,i) for i,(x,_) in enumerate(finite)):
        yield (Fraction(1),Fraction(0),-k),(0,Fraction(1))


def old_data():
    old = tuple(sorted(map(affine,OLD)))
    lines = {equation(a,b) for a,b in combinations(old,2)}
    rows = []
    hard = (1 << len(old))-1
    for line in sorted(lines):
        signs = tuple(sign(evaluate(line,p)) for p in old)
        axial = tuple(i for i,s in enumerate(signs) if not s)
        if len(axial)<3:
            continue
        rows.append((line,axial,sum(signs)))
        if len(axial)==5:
            hard &= ~((1 << axial[0]) | (1 << axial[-1]))
    assert len(rows)==18 and bin(hard).count('1')==15
    rich = tuple(l for l,_,_ in rows)
    finite = set(old) | {x for l,m in combinations(rich,2) if (x := intersection(l,m)) is not None}
    return old,rows,hard,tuple(sorted(finite)),rich


def status(axis,direction,old,rows,hard,odd):
    need = hard
    balance = 0
    for i,p in enumerate(old):
        d = sign(evaluate(axis,p))
        balance += d
        if not d:
            need &= ~(1 << i)
    minimum = 2+odd
    if abs(balance)<minimum:
        return 0
    old_set = frozenset(old)
    support = defaultdict(dict)
    for l,axial,base in rows:
        drift = sign(l[0]*direction[0]+l[1]*direction[1])
        if not drift:
            continue
        p = intersection(axis,l)
        if p in old_set:
            continue
        assert p is not None
        s = len(axial)
        ray_count = [(j+(old[i]>p))*2-s for j,i in enumerate(axial)]
        for u in range(-20-odd,21+odd,2):
            imbalance = abs(base-drift*u)
            if imbalance<minimum:
                continue
            mask = sum(1 << i for i,r in zip(axial,ray_count)
                       if abs(r)>=imbalance+1-odd) & need
            if mask:
                support[p][u] = support[p].get(u,0) | mask
    accessible = 0
    for options in support.values():
        for mask in options.values():
            accessible |= mask
    if accessible!=need:
        return 1
    states = {0:-30}
    for p,options in sorted(support.items()):
        later = states.copy()
        for covered,last in states.items():
            for u,mask in options.items():
                if u<=last or not mask & ~covered:
                    continue
                combined = covered | mask
                later[combined] = min(later.get(combined,30),u)
        if need in later:
            return 3
        states = later
    return 3 if not need else 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('odd',type=int,choices=(0,1))
    args = parser.parse_args()
    old,rows,hard,finite,rich = old_data()
    counts = Counter()
    other = []
    for axis,direction in carriers(finite,rich):
        result = status(axis,direction,old,rows,hard,args.odd)
        counts[result] += 1
        if result==3:
            other.append(axis)
    print('finite critical points',len(finite),'rich directions',len(rich))
    print('carrier sign classes',sum(counts.values()),'axis imbalance, missing pivotal support, rank failure, pass',
          tuple(counts[i] for i in range(4)))
    print('passing carriers',len(other),other[:10])
    assert not other


if __name__=='__main__':
    main()
