"""Construct exact affine cells independently for the Table 3 + three bound."""
import argparse
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from pathlib import Path

from audit_low_usefulness import OLD


def affine(p):
    return Fraction(p[0],p[2]),Fraction(p[1],p[2])


def integer_vector(values):
    scale = lcm(*(v.denominator for v in values))
    u = tuple(int(v*scale) for v in values)
    g = gcd(*u)
    return tuple(x//g for x in u)


def equation(p,q):
    x,y = p
    u,v = q
    line = integer_vector((y-v,u-x,x*v-y*u))
    return line if next(a for a in reversed(line) if a)>0 else tuple(-a for a in line)


def evaluate(line,p):
    return line[0]*p[0]+line[1]*p[1]+line[2]


def sign(n):
    return (n>0)-(n<0)


def ordered_cells(lines,old):
    out = set()
    for l in lines:
        base,next_point = sorted(p for p in old if not evaluate(l,p))[:2]
        x,y = base
        dx,dy = next_point[0]-x,next_point[1]-y
        cuts = set()
        for a,b,c in lines:
            slope = a*dx+b*dy
            if slope:
                cuts.add(-(a*x+b*y+c)/slope)
        affine_ends = [(x+t*dx,y+t*dy) for t in sorted(cuts)]
        endpoints = [integer_vector((-dx,-dy,Fraction(0)))]
        endpoints.extend(integer_vector((u,v,Fraction(1))) for u,v in affine_ends)
        endpoints.append(integer_vector((dx,dy,Fraction(0))))
        out.update(zip(endpoints,endpoints[1:]))
        out.update((p,p) for q,p in zip(affine_ends,endpoints[1:-1]) if q not in old)
    return sorted(out)


def halfplane_certificate(scores):
    active = [line if n>0 else tuple(-a for a in line) for line,n in scores if abs(n)==2]
    for lines in combinations(active,3):
        weights = [lines[j][0]*lines[k][1]-lines[j][1]*lines[k][0]
                   for j,k in ((1,2),(2,0),(0,1))]
        if all(w<0 for w in weights):
            weights = [-w for w in weights]
        if all(w>0 for w in weights):
            scale = gcd(*weights)
            weights = tuple(w//scale for w in weights)
            linear = tuple(sum(w*l[i] for w,l in zip(weights,lines)) for i in range(3))
            assert linear[:2]==(0,0)
            if linear[2]<0:
                return len(active),weights,lines,linear[2]
    raise AssertionError("no positive certificate")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table",type=Path)
    args = parser.parse_args()
    old = tuple(map(affine,OLD))
    lines = sorted({equation(p,q) for p,q in combinations(old,2)})
    scores = [(l,sum(sign(evaluate(l,p)) for p in old)) for l in lines]
    assert len(lines)==153 and min(abs(n) for _,n in scores)==2
    print("heavy halfplane certificate",halfplane_certificate(scores))
    witness = old+tuple(map(affine,((-4,4,1),(4,4,1),(0,-8,1))))
    determined = {equation(p,q) for p,q in combinations(witness,2)}
    assert len(set(witness))==24
    assert min(abs(sum(sign(evaluate(l,p)) for p in witness)) for l in determined)==1
    print("extension witness minimum imbalance",1)
    cells = ordered_cells(lines,old)
    critical = [(l if n>0 else tuple(-a for a in l),abs(n)) for l,n in scores if abs(n)<=4]
    assert len(cells)==27319 and len(critical)==24
    with args.table.open("w") as f:
        print(len(old),len(cells),len(critical),file=f)
        for p in OLD:
            print(*p,file=f)
        for a,b in cells:
            print(*a,*b,file=f)
        for l,n in critical:
            print(*l,n,file=f)
    print("cells, maximum absolute endpoint coordinate",len(cells),
          max(abs(x) for pair in cells for p in pair for x in p))


if __name__=="__main__":
    main()
