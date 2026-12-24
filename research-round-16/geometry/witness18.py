"""Replay the 17- and 18-old-point constructions in affine rational coordinates."""
from collections import Counter
from fractions import Fraction
from itertools import combinations

from four_triples import OLD

REMOVE = {(-961,961,520), (0,-961,260), (961,961,520)}
ADD = {(-20,36,3), (-8,-48,3), (28,12,3), (-24,11,17), (13,-83,34), (35,61,34)}


def distribution(plane):
    points = [(Fraction(x,z), Fraction(y,z)) for x,y,z in plane]
    assert len(set(points)) == len(points) == 24
    lines = set()
    for (x,y),(u,v) in combinations(points,2):
        coeff = (v-y, x-u, y*u-x*v)
        first = next(c for c in coeff if c)
        lines.add(tuple(c/first for c in coeff))
    hist = Counter()
    for a,b,c in lines:
        sides = [a*x+b*y+c for x,y in points]
        hist[abs(sum((s>0)-(s<0) for s in sides))] += 1
    return sorted(hist.items())


def main():
    original = set(OLD)
    eighteen = (original-REMOVE)|ADD
    seventeen = (eighteen-{(-3,1,1)})|{(-5,2,2)}
    for overlap, points in ((18,eighteen), (17,seventeen)):
        assert len(points&original)==overlap
        result = distribution(points)
        assert result[0][0]==2
        print("old", overlap, "determined lines", sum(n for d,n in result),
              "imbalance and number of lines", result)


if __name__ == "__main__":
    main()
