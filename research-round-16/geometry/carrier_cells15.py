"""Enumerate rational carrier lines sufficient for *all* real collinear insertions."""
from fractions import Fraction
from itertools import combinations

from collinear_insert15 import insert, plus
from four_triples import cross, dot, primitive


def order(p):
    return Fraction(p[0],p[2]), Fraction(p[1],p[2])


def arrangement_samples(lines):
    """Meet every relatively open face of an affine rational line arrangement."""
    if not lines:
        yield (0,0,1)
    for line in lines:
        a,b,c = line
        anchor = primitive((-c,0,a)) if a else primitive((0,-c,b))
        cuts = {anchor}
        for other in lines:
            p = cross(line,other)
            if p and p[2]:
                cuts.add(p)
        ordered = sorted(cuts,key=order)
        yield from ordered
        direction = (b,-a,0)
        if direction < (0,0,0):
            direction = tuple(-x for x in direction)
        ends = [tuple(-x for x in direction), *ordered, direction]
        normal = (a,b,0)
        scale = 1+max(abs(dot(other,normal)) for other in lines)
        for p,q in zip(ends,ends[1:]):
            sample = plus(p,q)
            yield sample
            # Every other line has a nonzero integer evaluation at sample.
            # Both perturbations stay in its open half-plane.
            yield plus(sample,normal,scale,1)
            yield plus(sample,normal,scale,-1)


def lines_at_events(critical):
    """Represent all lines relative to the supplied finite and ideal points."""
    dual = {primitive((x,z,-y)) for x,y,z in critical if x or z}
    for m,h,w in arrangement_samples(dual):
        yield primitive((m,-w,h))
    xs = sorted({Fraction(x,z) for x,_,z in critical if z})
    if not xs:
        xs = [Fraction(0)]
    offsets = [xs[0]-1,*xs,xs[-1]+1]
    offsets.extend((u+v)/2 for u,v in zip(xs,xs[1:]))
    for t in offsets:
        yield (t.denominator,0,-t.numerator)


def carriers(points):
    old_lines = {cross(p,q) for p,q in combinations(points,2)}
    critical = set(points)
    critical.update(p for l,m in combinations(old_lines,2) if (p := cross(l,m)))
    # Parallelism matters even if no two original secants are parallel.
    critical.update(primitive((b,-a,0)) for a,b,_ in old_lines)
    yield from lines_at_events(critical)


def insert_anywhere(points, count, minimum):
    points = tuple(primitive(p) for p in points)
    if len(set(points)) != len(points) or any(p is None or not p[2] for p in points):
        raise ValueError("need distinct finite base points")
    for axis in carriers(points):
        witness = insert(points,axis,count,minimum)
        if witness:
            return axis,witness
    return None
