"""Exact side counts for Figure 1(c) and two-orbit changes to Figure 6."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "research-round-1/13-16"))
from balance15 import SEEDS, line_partition, orbit


def crossing(first, second):
    a, b, c = first
    d, e, f = second
    det = a*e - d*b
    if det:
        return F(b*f-c*e, det), F(c*d-a*f, det)
    return None


def exact_alon_figure():
    # Figure 1(c), figs/12-points.tex. Scale x by 2 and y by 2/sqrt(3).
    points = {(0, 0), (2, 0), (1, 1), (-2, 0), (-4, 0), (3, -1),
              (4, -2), (2, 2), (3, 3)}
    # AF, BH and CD, in the scaled coordinates.
    lines = ((1, 3, 0), (1, 0, -2), (1, -3, 2))
    intersections = {crossing(a, b) for a, b in combinations(lines, 2)}
    assert None not in intersections
    points = {tuple(map(F, p)) for p in points} | intersections
    census, _ = line_partition(points)
    assert len(points) == 12 and min(census) == 2
    print("Alon figure:", sorted(census.items()))


def two_orbit_search():
    original = [orbit(tuple(map(F, p))) for p in SEEDS]
    baseline = frozenset().union(*original)
    _, rich = line_partition(baseline)
    candidates = {orbit(p) for a, b in combinations(rich, 2)
                  if (p := crossing(a, b)) is not None}
    candidates = [o for o in candidates if len(o) == 3 and o.isdisjoint(baseline)]
    assert len(candidates) == 25
    census = Counter()
    for removed in combinations(original, 2):
        remaining = baseline.difference(*removed)
        for added in combinations(candidates, 2):
            points = remaining.union(*added)
            assert len(points) == 21
            census[min(line_partition(points)[0])] += 1
    assert sum(census.values()) == 6300
    print("Two-orbit replacements:", sorted(census.items()))


if __name__ == "__main__":
    exact_alon_figure()
    two_orbit_search()
