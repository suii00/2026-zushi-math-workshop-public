"""Decide exactly whether one real point on each of two rational lines is feasible."""

from fractions import Fraction
from itertools import combinations

from carrier_cells15 import lines_at_events
from collinear_insert15 import imbalance, insert, plus
from four_triples import cross, dot, primitive, sign


def affine(p):
    return Fraction(p[0], p[2]), Fraction(p[1], p[2])


def det(a, b, c):
    return (
        (a[1] * b[2] - a[2] * b[1]) * c[0]
        + (a[2] * b[0] - a[0] * b[2]) * c[1]
        + (a[0] * b[1] - a[1] * b[0]) * c[2]
    )


def parts(line, old, axes):
    a, b, c = line
    cuts = {p for axis in axes if (p := cross(axis, line)) and p[2]}
    cuts.update(p for p in old if not dot(line, p))
    cuts.add(primitive((-c, 0, a)) if a else primitive((0, -c, b)))
    ordered = sorted(cuts, key=affine)
    direction = (b, -a, 0)
    if direction < (0, 0, 0):
        direction = tuple(-v for v in direction)
    ends = [tuple(-v for v in direction), *ordered, direction]
    return [(u, v) for u, v in zip(ends, ends[1:])] + [
        (p, p) for p in ordered if p not in old
    ]


def cells(line, other, old, axes, threshold):
    for pair in parts(line, old, (*axes, other)):
        p = plus(*pair)
        scores = tuple(sum(sign(det(p, o, q)) for q in old) for o in old)
        if any(abs(d) + 1 < threshold for d in scores):
            continue
        yield pair, scores, tuple(sign(dot(axis, p)) for axis in axes)


def in_part(p, ends):
    if not p or not p[2]:
        return False
    a, b = ends
    if a == b:
        return p == a
    return (not a[2] or affine(a) < affine(p)) and (not b[2] or affine(p) < affine(b))


def two_carriers(points, first, second, threshold):
    old = tuple(primitive(p) for p in points)
    first, second = primitive(first), primitive(second)
    if first == second:
        return insert(old, first, 2, threshold)
    axes = sorted({cross(p, q) for p, q in combinations(old, 2)})
    margins = [sum(sign(dot(l, p)) for p in old) for l in axes]
    right = list(cells(second, first, old, axes, threshold))
    masks = []
    for j, d in enumerate(margins):
        by_sign = {s: 0 for s in (-1, 0, 1)}
        for q, (_, _, ss) in enumerate(right):
            by_sign[ss[j]] |= 1 << q
        masks.append(
            {
                s: sum(
                    mask for t, mask in by_sign.items() if abs(d + s + t) >= threshold
                )
                for s in (-1, 0, 1)
            }
        )
    for ep, ds, ss in cells(first, second, old, axes, threshold):
        allowed = (1 << len(right)) - 1
        for sign_p, groups in zip(ss, masks):
            allowed &= groups[sign_p]
        while allowed:
            low = allowed & -allowed
            allowed ^= low
            eq, es, _ = right[low.bit_length() - 1]
            if ep[0] == ep[1] or eq[0] == eq[1]:
                p, line = (ep[0], second) if ep[0] == ep[1] else (eq[0], first)
                other = insert(old + (p,), line, 1, threshold)
                if other:
                    return (p, other[0]) if ep[0] == ep[1] else (other[0], p)
                continue
            for o, u, v in zip(old, ds, es):
                corners = {sign(det(p, o, q)) for p in ep for q in eq}
                signs = (
                    {-1, 0, 1}
                    if {-1, 1} <= corners
                    else corners - {0}
                    if len(corners) > 1
                    else corners
                )
                if not any(
                    abs(u + s) >= threshold and abs(v - s) >= threshold for s in signs
                ):
                    break
            else:
                # The remaining unknown signs are precisely those of the line
                # joining the two points against the old points. Order cannot
                # swap while the hits remain inside these disjoint open cells.
                critical = {*old, *ep, *eq, cross(first, second)}
                for carrier in lines_at_events(critical):
                    p, q = cross(carrier, first), cross(carrier, second)
                    if in_part(p, ep) and in_part(q, eq) and p != q:
                        if imbalance(old + (p, q)) >= threshold:
                            return p, q
    return None
