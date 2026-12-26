"""Exact arithmetic checks for finite restrictions of the feedback formula."""

from fractions import Fraction as Q
from itertools import combinations
from math import ceil


def solve(points, b):
    # Primal by interpolation. A weight denotes the fraction of total excess.
    options = [(v, ((i, Q(1)),)) for i, (u, v) in enumerate(points) if u <= b]
    for i, j in combinations(range(len(points)), 2):
        u, v = points[i]
        x, y = points[j]
        if u < b < x:
            w = (b-u)/(x-u)
            options.append(((1-w)*v + w*y, ((i, 1-w), (j, w))))
    least, weights = min(options)

    # Dual by intersecting constraints on the vertical intercept.
    slopes = {Q(0)}
    for (u, v), (x, y) in combinations(points, 2):
        if x > u and v > y:
            slopes.add((v-y)/(x-u))
    best, s = max((min(v+t*(u-b) for u, v in points), t) for t in slopes)
    assert least == best and all(v+s*u >= best+s*b for u, v in points)
    return weights, least, s


def audit(r):
    # TreeOptimal and BinarySquares. Each triple is (feedback, order, excess).
    data = [(0, 31*j-5, 6*j-1) for j in range(1, r+1)]
    data += [(j+1, 5*(2*j+1), 2*j+1) for j in range(r)]
    # Also take mixtures built inside one component by the five-vertex join.
    data += [(j, 31*i+10*j-5, 6*i+2*j-1) for i in range(1, r+1)
             for j in range(1, r+1)]
    data.sort(key=lambda row: Q(row[0], row[2]))
    points = [(Q(a, d), Q(n, d)) for a, n, d in data]
    cuts = sorted({Q(t, 20) for t in range(31)} | {u for u, _ in points})
    boundary = []
    tests = 0
    for b in cuts:
        weights, value, s = solve(points, b)
        assert sum(w for _, w in weights) == 1
        assert sum(w*points[i][0] for i, w in weights) <= b
        assert value >= max(5, Q(31, 6)*(1-2*b))
        boundary.append((b, value))
        for k in (2, 3, 12, 31, 1000):
            for gain in (0, 1, 5):
                total = k + 1 + gain
                count = [(data[i], ceil(total*w / data[i][2])) for i, w in weights]
                assert sum(d*p for (_, _, d), p in count) - gain >= k+1
                assert sum(a*(p-1) for (a, _, _), p in count) <= total*b
                assert sum(n*(p-1) for (_, n, _), p in count) <= total*value
                assert sum(n*p for (_, n, _), p in count) >= total*value
                y = value + s*b
                assert (k-s*k*b/y)*y == k*value
                tests += 1
    slopes = [(y-v)/(x-u) for (u, v), (x, y) in zip(boundary, boundary[1:])]
    assert slopes == sorted(slopes) and max(slopes) == 0
    print(r, len(points), len(cuts), tests, boundary[0][1], boundary[-1][1])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for size in (1, 3, 6):
        audit(size)
