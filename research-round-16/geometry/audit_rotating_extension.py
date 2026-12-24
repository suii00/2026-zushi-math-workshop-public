"""Independently count signs at algebraic cuts for the symmetric extensions."""

from collections import Counter
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations
from math import gcd, isqrt, lcm

from four_triples import OLD


BASE = tuple((Q(x, z), Q(y, z)) for x, y, z in OLD)
INDEX = {pair: i for i, pair in enumerate(combinations(range(24), 2))}


def sign(value):
    return (value > 0) - (value < 0)


def turn(p):
    x, y = p
    return (y - x) / 2, (-3*x - y) / 2


def line(p, q):
    x, y = p
    u, v = q
    a, b, c = y - v, u - x, x*v - y*u
    scale = a or b
    return a / scale, b / scale, c / scale


def meet(l, m):
    a, b, c = l
    u, v, w = m
    det = a*v - b*u
    if det:
        return (b*w - c*v) / det, (c*u - a*w) / det
    return None


def line_score(l, points):
    a, b, c = l
    return sum(sign(a*x + b*y + c) for x, y in points)


def direct_min(p):
    r = turn(p)
    points = BASE + (p, r, turn(r))
    assert len(set(points)) == len(points)
    scores = {l: line_score(l, points) for l in {line(a, b) for a, b in combinations(points, 2)}}
    return min(map(abs, scores.values())), scores


def coefficients(p, q, r):
    # A point is (constant point, velocity). Expand the affine determinant.
    (x, y), (dx, dy) = p
    (u, v), (du, dv) = q
    (s, t), (ds, dt) = r
    u, v, s, t = u-x, v-y, s-x, t-y
    du, dv, ds, dt = du-dx, dv-dy, ds-dx, dt-dy
    values = du*dt-dv*ds, du*t+u*dt-dv*s-v*ds, u*t-v*s
    scale = lcm(*(term.denominator for term in values))
    return tuple(int(term*scale) for term in values)


def zeroes(poly):
    a, b, c = poly
    if not a:
        return [Q(-c, b)] if b else []
    if a < 0:
        a, b, c = -a, -b, -c
    common = reduce(gcd, (a, b, c))
    a, b, c = a//common, b//common, c//common
    d = b*b - 4*a*c
    if d < 0:
        return []
    k = isqrt(d)
    if k*k == d:
        return {Q(-b-k, 2*a), Q(-b+k, 2*a)}
    return [(a, b, c, -1), (a, b, c, 1)]


def representatives(cuts):
    # Refine all isolating intervals simultaneously, with strictly positive
    # gaps. Their intervening rational midpoints represent the open intervals.
    if not cuts:
        return [Q(0)]
    k = 1 << 8
    while True:
        bounds = []
        for root in cuts:
            if isinstance(root, Q):
                bounds.append((root, root, root))
            else:
                a, b, c, branch = root
                floor = isqrt((b*b - 4*a*c) * k*k)
                ends = sorted((Q(-b*k + branch*i, 2*a*k) for i in (floor, floor+1)))
                bounds.append((*ends, root))
        bounds.sort(key=lambda row: row[0])
        if all(first[1] < second[0] for first, second in zip(bounds, bounds[1:])):
            break
        k *= k
    return ([bounds[0][0] - 1, bounds[-1][1] + 1]
            + [root for _, _, root in bounds]
            + [(a[1]+b[0])/2 for a, b in zip(bounds, bounds[1:])])


def value_sign(poly, root):
    a, b, c = poly
    if isinstance(root, Q):
        n, q = root.numerator, root.denominator
        return sign((a*n+b*q)*n+c*q*q)
    u, v, w, branch = root
    # Reduce a*t^2+b*t+c modulo the cut's defining quadratic.
    linear, constant = u*b-a*v, u*c-a*w
    rational = 2*u*constant-v*linear
    radical = branch*linear
    s, r = sign(rational), sign(radical)
    if s == r or not r:
        return s
    if not s:
        return r
    return s * sign(rational*rational-radical*radical*(v*v-4*u*w))


def inspect(p, q):
    velocity = q[0]-p[0], q[1]-p[1]
    motions = tuple((x, (Q(0), Q(0))) for x in BASE) + (
        (p, velocity), (turn(p), turn(velocity)), (turn(turn(p)), turn(turn(velocity))),
    )
    constant = [0]*len(INDEX)
    nonconstant = []
    cuts = set()
    for i, j, k in combinations(range(24), 3):
        poly = coefficients(motions[i], motions[j], motions[k])
        x, y, z = INDEX[i, j], INDEX[i, k], INDEX[j, k]
        if poly[0] or poly[1]:
            nonconstant.append((poly, x, y, z))
            cuts.update(zeroes(poly))
        else:
            s = sign(poly[2])
            constant[x] += s
            constant[y] -= s
            constant[z] += s
    high = 0
    for point in representatives(cuts):
        scores = constant.copy()
        for poly, x, y, z in nonconstant:
            s = value_sign(poly, point)
            scores[x] += s
            scores[y] -= s
            scores[z] += s
        high = max(high, min(map(abs, scores)))
    return len(cuts), high


def main():
    assert set(map(turn, BASE)) == set(BASE)
    lines = {}
    for p, q in combinations(BASE, 2):
        lines.setdefault(line(p, q), (p, q))
    assert len(lines) == 153
    fixed = set()
    rich = []
    for l, (p, q) in lines.items():
        fixed.add(meet(l, line(turn(p), turn(q))))
        a, b, c = l
        if sum(a*x + b*y + c == 0 for x, y in BASE) >= 3:
            rich.append((p, q))
    fixed.difference_update((*BASE, (Q(0), Q(0)), None))
    finite_max = max(direct_min(p)[0] for p in fixed)
    tally = [inspect(p, q) for p, q in rich]
    cut_count = sum(count for count, _ in tally)
    sweep_max = max(high for _, high in tally)
    sharp, scores = direct_min((Q(-4), Q(4)))
    print("fixed orbit generators", len(fixed), "maximum minimum imbalance", finite_max)
    print("rich lines", len(rich), "quadratic and rational cuts", cut_count,
          "direct cut and interval evaluations", 2*cut_count+len(rich))
    print("maximum minimum imbalance on rich lines", sweep_max)
    print("sharp example minimum", sharp, "line imbalance counts",
          sorted(Counter(map(abs, scores.values())).items()))
    assert (len(fixed), len(rich), cut_count) == (129, 18, 2250)
    assert (finite_max, sweep_max, sharp) == (1, 1, 1)


if __name__ == "__main__":
    main()
