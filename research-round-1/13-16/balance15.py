"""Search 3-point orbit mutations at intersections of rich lines of the 21-point witness."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm

# Author coordinate list in figs/unbalanced-2-21-simple.tex (arXiv:2506.00224v1).
# Divide all x coordinates by sqrt(3); this invertible affine map preserves side counts.
SEEDS = [("-3", "1"), ("36/11", "20/11"), ("3/2", "5/2"), ("1", "1"),
         ("1/2", "-1/2"), ("961/520", "961/520"), ("-7/8", "13/40")]


def orbit(p):
    points = set()
    x, y = p
    for _ in range(3):
        points.add((x, y))
        x, y = (-x-y)/2, (3*x-y)/2
    assert (x, y) == p
    return frozenset(points)


def line_partition(points):
    scale = lcm(*(c.denominator for p in points for c in p))
    pts = [(int(x*scale), int(y*scale)) for x, y in points]
    lines = set()
    for (x, y), (u, v) in combinations(pts, 2):
        a, b, c = y-v, u-x, x*v-u*y
        d = gcd(gcd(a, b), c)
        if (a, b) < (0, 0):
            d = -d
        lines.add((a//d, b//d, c//d))
    census = Counter()
    rich = []
    for a, b, c in lines:
        signs = [a*x+b*y+c for x, y in pts]
        imbalance = abs(sum((v>0)-(v<0) for v in signs))
        census[imbalance] += 1
        if signs.count(0) >= 3:
            rich.append((a*scale, b*scale, c))
    return census, rich


if __name__ == "__main__":
    orbits = [orbit(tuple(map(F, p))) for p in SEEDS]
    baseline = frozenset().union(*orbits)
    census, rich = line_partition(baseline)
    assert len(baseline) == 21 and min(census) == 2
    print("baseline:", len(baseline), "points,", sum(census.values()), "lines,", len(rich),
          "rich lines; minimum =", min(census), "attained on", census[2])
    candidates = set()
    for (a,b,c), (d,e,f) in combinations(rich, 2):
        det = a*e - d*b
        if det:
            delta = orbit((F(b*f-c*e, det), F(c*d-a*f, det)))
            if len(delta) == 3 and delta.isdisjoint(baseline):
                candidates.add(delta)
    additions, replacements = Counter(), Counter()
    for delta in candidates:
        additions[min(line_partition(baseline | delta)[0])] += 1
        for old in orbits:
            replacements[min(line_partition((baseline - old) | delta)[0])] += 1
    print("new 3-point orbits:", len(candidates))
    print("24-point additions, histogram of b:", dict(sorted(additions.items())))
    print("21-point replacements, histogram of b:", dict(sorted(replacements.items())))
