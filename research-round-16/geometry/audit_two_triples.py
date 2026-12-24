"""Check the two-triple geometry candidates using affine determinants."""

from fractions import Fraction as Q
from itertools import combinations

from disjoint_triples import candidates as disjoint_candidates
from four_triples import OLD
from shared_two_useful import geometries as shared_candidates


def affine(points):
    return tuple((Q(x, z), Q(y, z)) for x, y, z in points)


def line(p, q):
    x, y = p
    u, v = q
    a, b, c = y - v, u - x, x * v - y * u
    scale = a or b
    return a / scale, b / scale, c / scale


def sides(line, points):
    a, b, c = line
    values = (a * x + b * y + c for x, y in points)
    return tuple((value > 0) - (value < 0) for value in values)


def main():
    old = affine(OLD)
    lines = sorted({line(p, q) for p, q in combinations(old, 2)})
    old_sides = tuple(sides(eq, old) for eq in lines)
    deletion_rows = []
    for deleted in combinations(range(len(old)), 3):
        remaining = [i for i in range(len(old)) if i not in deleted]
        active = []
        for index, signs in enumerate(old_sides):
            if sum(signs[i] == 0 for i in remaining) >= 2:
                active.append((index, sum(signs[i] for i in remaining)))
        deletion_rows.append(active)

    shared, shared_moving, _ = shared_candidates()
    _, disjoint_partial = disjoint_candidates()
    assert not shared_moving and all(not moving for _, moving in disjoint_partial)
    disjoint = {pts for pts, _ in disjoint_partial}
    assert len(shared) == 186 and len(disjoint) == 12 and len(deletion_rows) == 1330
    for label, candidates in (("shared", shared), ("disjoint", disjoint)):
        tested = 0
        for pts in sorted(candidates):
            new = affine(pts)
            increments = tuple(sum(sides(eq, new)) for eq in lines)
            for active in deletion_rows:
                assert any(abs(delta + increments[index]) <= 2 for index, delta in active), (label, pts)
                tested += 1
        print(label, "candidates", len(candidates), "deletion/configuration pairs", tested,
              "all had an old determined line with imbalance at most 2")


if __name__ == "__main__":
    main()
