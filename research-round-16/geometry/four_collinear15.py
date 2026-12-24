"""Exact incidence and pivot bounds for four collinear replacement points."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-10/geometry"))
from replace15 import (configurations, cross, dot, int_certificate, lines,
                       normalized, rational_certificate)


def check_incidence(points):
    old_lines = {normalized(cross(p, q)) for p, q in combinations(points, 2)}
    rich = {line for line in old_lines if sum(dot(line, p) == 0 for p in points) >= 3}
    crossings = set()
    for first, second in combinations(rich, 2):
        point = cross(first, second)
        if point[2]:
            crossings.add(normalized(point))
    crossings.difference_update(normalized(point) for point in points)

    origin = (0, 0, 1)
    central = {line for line in rich if dot(line, origin) == 0}
    incidence = Counter()
    exceptional = {}
    for point in sorted(crossings):
        rich_through = {line for line in rich if dot(line, point) == 0}
        other_through = {line for line in old_lines - rich if dot(line, point) == 0}
        incidence[len(rich_through), len(other_through)] += 1
        if len(rich_through) >= 3:
            assert point == origin and rich_through == central and not other_through
        if other_through:
            line, = other_through
            assert line not in exceptional
            assert rich_through.isdisjoint(central)
            exceptional[line] = (point, sorted(rich_through))

    assert len(rich) == 18 and len(central) == 3
    assert incidence == {(2, 0): 66, (2, 1): 9, (3, 0): 1}
    assert len(exceptional) == 9
    print("old lines", len(old_lines), "rich lines", len(rich),
          "central rich lines", sorted(central))
    print("external crossings by (rich degree, other old degree):", sorted(incidence.items()))
    print("nine additional old lines, their exterior crossing, and rich lines through it")
    for line, (point, pencil) in sorted(exceptional.items()):
        print(line, point, *pencil)
    return old_lines


def check_pivots(points, old_lines, rational_points):
    int_rows = []
    for line in old_lines:
        values = [dot(line, point) for point in points]
        int_rows.append(([i for i, v in enumerate(values) if v == 0],
                         {i for i, v in enumerate(values) if v > 0},
                         {i for i, v in enumerate(values) if v < 0}))
    rational_rows = []
    for order, delta in lines(rational_points):
        (x, y), (u, v) = (rational_points[i] for i in order[:2])
        a, b, c = y - v, u - x, x * v - y * u
        scale = a or b
        values = [(a * s + b * t + c) / scale for s, t in rational_points]
        rational_rows.append((order, delta, [(q > 0) - (q < 0) for q in values]))

    totals = Counter()
    all_ids = set(range(len(points)))
    for removed in combinations(range(len(points)), 3):
        dead = set(removed)
        hard, capacities = int_certificate(int_rows, all_ids - dead, 6)
        assert (hard, capacities) == rational_certificate(rational_rows, dead, 6)
        assert len(hard) >= 12 and all(a <= b for a, b in zip(capacities[:3], (2, 2, 3)))
        totals[len(hard), capacities[:3]] += 1
    assert sum(totals.values()) == 1330
    print("omissions by (hard pivots, two/three/four-new line capacities):", sorted(totals.items()))


def main():
    source = ROOT / "research-round-6/geometry/OldLines15.lean"
    points = [tuple(map(int, point)) for point in
              re.findall(r"⟨(-?\d+),(-?\d+),(\d+)⟩", source.read_text())]
    rational_points = configurations()[1]
    assert len(points) == 21
    assert [(Fraction(x, z), Fraction(y, z)) for x, y, z in points] == rational_points
    old_lines = check_incidence(points)
    check_pivots(points, old_lines, rational_points)


if __name__ == "__main__":
    main()
