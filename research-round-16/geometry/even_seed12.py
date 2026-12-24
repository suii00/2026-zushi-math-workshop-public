"""Exact integer checks for the 12-point seed and its extensions on y=0."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd


SEED = ((-12,0),(-6,0),(-3,1),(0,0),(3,3),(6,-2),
        (6,0),(6,4),(6,6),(9,-3),(9,9),(12,-6))


def equation(first,second):
    x,y = first
    u,v = second
    coefficients = (y-v,u-x,x*v-u*y)
    size = gcd(*coefficients)
    if next(c for c in coefficients if c)<0:
        size = -size
    return tuple(c//size for c in coefficients)


def half_sides(points,line):
    a,b,c = line
    values = tuple(a*x+b*y+c for x,y in points)
    return sum(v>0 for v in values),sum(v<0 for v in values)


def certificates(points):
    lines = {equation(a,b) for a,b in combinations(points,2)}
    counts = Counter(abs(x-y) for line in lines for x,y in (half_sides(points,line),))
    return lines,counts


def extend(t):
    return SEED+tuple((sign*(12+j),0) for j in range(1,t+1) for sign in (-1,1))


def main():
    lines,counts = certificates(SEED)
    assert counts=={2:12,4:6,6:9,8:6,10:3}
    cuts = {Fraction(-c,a) for a,_,c in lines if a}
    assert min(cuts)==-12 and max(cuts)==Fraction(54,5)
    assert half_sides(SEED,(0,1,0))==(5,3)
    print('seed line counts by imbalance',sorted(counts.items()))
    print('finite old-line intersections with y=0',min(cuts),max(cuts))
    for t in (1,2,3,6,16,24):
        points = extend(t)
        assert len(set(points))==12+2*t
        extended,counts = certificates(points)
        assert min(counts)==2 and half_sides(points,(0,1,0))==(5,3)
        print('size, determined lines, minimum imbalance',len(points),len(extended),min(counts))


if __name__=='__main__':
    main()
