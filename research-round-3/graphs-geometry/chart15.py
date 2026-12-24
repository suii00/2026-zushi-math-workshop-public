"""Exhaust every change of affine chart for two rational point configurations."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "research-round-2/geometry-graphs"))
from balance import SEEDS, crossing, orbit


def charts(points):
    # Normalize the horizon to x + slope*y + c = 0 by allowing global sign reversal.
    breaks = sorted({F(x1-x0, y0-y1) for (x0,y0),(x1,y1) in combinations(points,2) if y0 != y1})
    slopes = [breaks[0]-1, *((a+b)/2 for a,b in zip(breaks,breaks[1:])), breaks[-1]+1]
    masks = {}
    all_bits = (1 << len(points)) - 1
    for slope in slopes:
        values = [x+slope*y for x,y in points]
        order = sorted(range(len(points)), key=values.__getitem__)
        assert len(set(values)) == len(values)
        masks.setdefault(0, (slope, min(values)-1))
        mask = 0
        for j in range(len(order)-1):
            mask |= 1 << order[j]
            masks.setdefault(min(mask, mask ^ all_bits),
                             (slope, (values[order[j]]+values[order[j+1]])/2))
    return masks


def sides(points):
    parts = set()
    for a,b in combinations(points,2):
        signs = [(b[0]-a[0])*(v-a[1])-(b[1]-a[1])*(u-a[0]) for u,v in points]
        pos = sum(1<<i for i,v in enumerate(signs) if v>0)
        neg = sum(1<<i for i,v in enumerate(signs) if v<0)
        parts.add(tuple(sorted((pos,neg))))
    return parts


def count(mask):
    return bin(mask).count("1")


def census(points):
    regions = charts(points)
    parts = sides(points)
    # Dual projective line arrangement. Adding a dual line split at k distinct
    # old intersections adds k regions; concurrency m contributes m-1 overall.
    expected = 1 + sum(len(points)-count(pos|neg)-1 for pos,neg in parts)
    assert len(regions)==expected
    hist = Counter()
    for mask,(slope,threshold) in regions.items():
        score = min(abs(count(pos^((pos|neg)&mask))-count(neg^((pos|neg)&mask)))
                    for pos,neg in parts)
        # Compute actual transformed coordinates for a second check.
        # (x,y,1) -> (y,1,x+slope*y-threshold) has determinant 1.
        new_points = [(y/(x+slope*y-threshold), 1/(x+slope*y-threshold)) for x,y in points]
        raw_score = min(abs(count(p)-count(n)) for p,n in sides(new_points))
        assert score == raw_score
        if score == 2:
            assert mask==0
        hist[score] += 1
    return len(parts), len(regions), sorted(hist.items())


if __name__ == "__main__":
    alon = {(-4,0),(-2,0),(0,0),(1,1),(2,0),(2,2),(3,-1),(3,3),(4,-2)}
    alon.update(crossing(a,b) for a,b in combinations([(1,3,0),(1,0,-2),(1,-3,2)],2))
    points12 = sorted(tuple(map(F,p)) for p in alon)
    points21 = sorted(frozenset().union(*(orbit(tuple(map(F,p))) for p in SEEDS)))
    for points in [points12,points21]:
        print(len(points), census(points))
