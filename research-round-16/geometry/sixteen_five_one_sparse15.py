"""Five on a sparse axis and precisely one selected exterior-pair triple."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations
from operator import or_

from audit_low_usefulness import LINES, OLD, OLD_SET, ON, RICH, bits, meet, population, side
from collinear_insert15 import plus
from four_triples import cross
from sixteen_five_outer15 import deletion_orbits, pivot_profile
from sixteen_five_three_axes15 import placed_role, three_masks
from sixteen_general_bound15 import ORIGIN


def axis_samples(index, fixed, extra):
    """All incidences, side signs and relative ranks for one exterior mover."""
    line = LINES[index]
    a,b,c = line
    anchor = (Fraction(-c,a),Fraction(0)) if a else (Fraction(0),Fraction(-c,b))
    from four_triples import primitive
    x,y = anchor
    cuts = {primitive((x.numerator*y.denominator,y.numerator*x.denominator,x.denominator*y.denominator))}
    cuts.update(p for p in (*OLD,*fixed) if not side(line,p))
    for j in set(RICH)|{extra}:
        p = cross(line,LINES[j])
        if p and p[2]:
            cuts.add(p)
    order = sorted(cuts,key=lambda p:(Fraction(p[0],p[2]),Fraction(p[1],p[2])))
    direction = (b,-a,0)
    if direction < (0,0,0):
        direction = tuple(-v for v in direction)
    ends = [tuple(-v for v in direction),*order,direction]
    return tuple([*order,*(plus(u,v) for u,v in zip(ends,ends[1:]))])


@lru_cache(maxsize=150000)
def exterior_shapes(arms,m):
    """First two points on m, third off m; only geometry of the selected arms."""
    out = set()
    for n in (1,2):
        for through_c in combinations(arms,n):
            rest = set(arms)-set(through_c)
            ab = {meet(LINES[m],LINES[i]) for i in rest}
            if None in ab or len(ab)>2:
                continue
            if n==2:
                c = meet(*(LINES[i] for i in through_c))
                if not c or c==ORIGIN or not side(LINES[m],c):
                    continue
                if any(not side(LINES[i],c) for i in rest):
                    continue
                if len(ab)==2:
                    slots=[(*sorted(ab),c)]
                else:
                    a,=ab
                    slots=((a,b,c) for b in axis_samples(m,(a,c),m))
            else:
                assert len(ab)==2
                a,b=sorted(ab)
                slots=((a,b,c) for c in axis_samples(through_c[0],(a,b),m))
            for a,b,c in slots:
                if any(p in OLD_SET for p in (a,b,c)) or len({a,b,c})!=3 or c==ORIGIN or not side(LINES[m],c):
                    continue
                if any(not side(LINES[i],c) for i in rest):
                    continue
                if any(sum(not side(LINES[i],p) for p in (a,b,c)) not in (1,2) for i in arms):
                    continue
                out.add((*sorted((a,b)),c))
    return tuple(sorted(out))


def joint(hard,rows,arms,m,ext):
    # Non-M lines may be unselected; a selected line contains at most one
    # axial point. The axial hits on different lines need not be distinct.
    groups = [placed_role(m,hard,rows,ext,1)]
    for i in RICH:
        if i==m or i not in rows:
            continue
        e = sum(not side(LINES[i],p) for p in ext)
        if i in arms:
            if not 1<=e<=2:
                return False
            groups.append(placed_role(i,hard,rows,ext,2-e))
        else:
            group = {(0,0,0)}
            for r in (0,1):
                if e+r<=2:
                    group |= placed_role(i,hard,rows,ext,r)
            groups.append(group)
    future = [0]*(len(groups)+1)
    for j in reversed(range(len(groups))):
        future[j] = future[j+1] | reduce(or_,(o for o,e,a in groups[j]),0)
    states = {(0,0):0}
    for j,group in enumerate(groups):
        next_states = {}
        missing=hard & ~future[j+1]
        for (o,e),a in states.items():
            for old,fresh,axial in group:
                seen=o|old
                if population(missing & ~seen)>1:
                    continue
                key=seen,e|fresh
                next_states[key]=max(next_states.get(key,-1),a+axial)
        states=next_states
        if not states:
            return False
    return any(e==7 and population(hard & ~o)<=1 and a>=3+population(hard & ~o)
               for (o,e),a in states.items())


def verify_degrees():
    for m,line in enumerate(LINES):
        hits=Counter(p for i in RICH if i!=m and (p:=meet(line,LINES[i])))
        assert sum(sorted(hits.values(),reverse=True)[:2])<=3
    assert all(i in RICH and len(ON[i])==3 for i,l in enumerate(LINES) if not side(l,ORIGIN))


def run(start,stop,log):
    verify_degrees()
    counts=Counter()
    for j,dead in enumerate(deletion_orbits()):
        if not start<=j<stop:
            continue
        hard,rows,pairs,axes=pivot_profile(dead)
        h=population(hard)
        if h>=14:
            continue
        triples=three_masks(hard,rows)
        for n in (4,5):
            if h>1+2+2*n:
                continue
            for arms in combinations(pairs,n):
                left=hard & ~reduce(or_,(pairs[i] for i in arms),0)
                if population(left)>3:
                    continue
                for m,masks in triples.items():
                    if m in arms or not any(population(left & ~z)<=1 for z in masks):
                        continue
                    for ext in exterior_shapes(arms,m):
                        counts[h,n,"templates"]+=1
                        if joint(hard,rows,arms,m,ext):
                            counts[h,n,"joint"]+=1
                            print(j,dead,arms,m,ext,file=log,flush=True)
    print(start,stop,sorted(counts.items()),flush=True)


if __name__=="__main__":
    import argparse
    from pathlib import Path
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("survivors",type=Path)
    cli.add_argument("--range",nargs=2,type=int,default=(0,6783))
    args=cli.parse_args()
    with args.survivors.open("w") as out:
        run(*args.range,out)
