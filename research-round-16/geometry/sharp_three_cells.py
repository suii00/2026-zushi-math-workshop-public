"""Exact arrangement cells for three arbitrary additions to the Table 3 configuration."""
import argparse
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from four_triples import OLD, LINES, ROWS, cross, dot, sign


def arrangement():
    cells = set()
    for line in LINES:
        a, b, _ = line
        direction = (b, -a, 0)
        if direction < (0, 0, 0):
            direction = tuple(-v for v in direction)
        intersections = {cross(line, other) for other in LINES}
        order = sorted((p for p in intersections if p and p[2]),
                       key=lambda p: (Fraction(p[0], p[2]), Fraction(p[1], p[2])))
        extended = [tuple(-x for x in direction)] + order + [direction]
        cells.update(zip(extended, extended[1:]))
        cells.update((p, p) for p in order if p not in OLD)
    return sorted(cells)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    # Positive linear combination of the three heavier-side inequalities.
    indices = (19, 35, 84)
    halfplanes = [tuple(sign(ROWS[i][1]) * x for x in LINES[i]) for i in indices]
    assert all(sum(sign(dot(l, p)) for p in OLD) == 2 for l in halfplanes)
    summed = tuple(sum(w * l[j] for w, l in zip((39, 163, 38), halfplanes)) for j in range(3))
    assert summed == (0, 0, -765)
    print("collinear case", halfplanes, "positive weighted sum", summed)
    critical = [(line, sum(sign(dot(line, p)) for p in OLD)) for line in LINES]
    critical = [(line, score) for line, score in critical if abs(score) < 5]
    cells = arrangement()
    # The same 24-point example is independently used by rotating_extension.
    points = OLD + ((-4, 4, 1), (4, 4, 1), (0, -8, 1))
    determined = {cross(p, q) for p, q in combinations(points, 2)}
    minimum = min(abs(sum(sign(dot(l, p)) for p in points)) for l in determined)
    assert minimum == 1
    print("24-point lower witness", len(determined), "determined lines, minimum", minimum)
    with args.output.open("w", encoding="ascii") as out:
        print(len(OLD), len(cells), len(critical), file=out)
        for p in OLD:
            print(*p, file=out)
        for x, y in cells:
            print(*x, *y, file=out)
        for line, score in critical:
            print(*line, score, file=out)
    print(len(LINES), "support lines,", len(cells), "point or open segment/ray cells,",
          len(critical), "critical old-determined lines")


if __name__ == "__main__":
    main()
