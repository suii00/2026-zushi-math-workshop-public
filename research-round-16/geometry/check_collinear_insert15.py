"""Compare the line sweep with explicit order types, then replay the 20-old census."""
import argparse
from fractions import Fraction
from itertools import combinations

from collinear_insert15 import insert
from four_triples import OLD, cross
from rotating_extension import orbit


def orient(p, q, r):
    return (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])


def direct(points):
    return min(abs(sum((v > 0) - (v < 0) for v in
                       (orient(p,q,r) for r in points))) for p,q in combinations(points,2))


def brute(points, line, count):
    # Enumerate all cut points and up to count distinct rational witnesses in
    # each neighboring interval, using affine coordinates and raw orientations.
    old = tuple((Fraction(x,z),Fraction(y,z)) for x,y,z in points)
    a,b,c = line
    origin = (Fraction(-c,a),Fraction(0)) if a else (Fraction(0),Fraction(-c,b))
    unit = (origin[0]+b,origin[1]-a)
    cuts = {Fraction(0)}
    for p,q in combinations(old,2):
        d = orient(p,q,origin)
        slope = orient(p,q,unit)-d
        if slope:
            cuts.add(-d/slope)
    for x,y in old:
        if a*x+b*y+c == 0:
            cuts.add((x-origin[0])/b if b else (origin[1]-y)/a)
    ordered = sorted(cuts)
    candidates = set(cuts)
    for j in range(1,count+1):
        candidates.update((ordered[0]-j, ordered[-1]+j))
        for u,v in zip(ordered,ordered[1:]):
            candidates.add(u+(v-u)*Fraction(j,count+1))
    pool = sorted({(origin[0]+t*b,origin[1]-t*a) for t in candidates} - set(old))
    # Use numerator-scaled integer determinants to keep the enumeration small.
    pts = old+tuple(pool)
    hom = [(x.numerator*y.denominator, y.numerator*x.denominator,
            x.denominator*y.denominator) for x,y in pts]
    def sides(i,j):
        x,y,z = hom[i]
        a,b,c = hom[j]
        return tuple((d>0)-(d<0) for d in
                     ((y*c-z*b)*u+(z*a-x*c)*v+(x*b-y*a)*w for u,v,w in hom))
    table = {(i,j):sides(i,j) for i,j in combinations(range(len(pts)),2)}
    fixed = tuple(range(len(old)))
    best = 0
    for ids in combinations(range(len(old),len(pts)),count):
        all_ids = fixed+ids
        best = max(best, min(abs(sum(table[p,q][i] for i in all_ids))
                             for p,q in combinations(all_ids,2)))
    return best


def check_small():
    cases = [
        ((0,0,1),(2,0,1),(0,2,1),(1,1,1)),
        ((-2,0,1),(2,1,1),(0,-2,1),(1,2,1),(0,1,1)),
    ]
    seen = set()
    for old in cases:
        for axis in ((0,1,0),(1,0,1),(2,-1,1),(1,1,-4)):
            for k in (2,3):
                best = brute(old,axis,k)
                for threshold in range(best+2):
                    got = insert(old,axis,k,threshold)
                    assert (got is not None) == (threshold <= best)
                    if got:
                        affine = [(Fraction(x,z),Fraction(y,z)) for x,y,z in old + got]
                        assert direct(affine) >= threshold
                seen.add(best)
    print("16 small instances agree with affine order-type enumeration; maxima", sorted(seen))


def check_old():
    total = 0
    for i,p in enumerate(OLD):
        if p != min(orbit(p)):
            continue
        old = tuple(q for q in OLD if q != p)
        axes = sorted({cross(a,b) for a,b in combinations(old,2)})
        assert all(insert(old,axis,4,2) is None for axis in axes)
        total += len(axes)
        print("deleted index",i,"axes",len(axes),"without feasible insertion",flush=True)
    assert total == 981


def check_carriers():
    from carrier_cells15 import arrangement_samples, insert_anywhere
    from four_triples import dot, sign

    axes = ((1,0,0),(0,1,0),(1,1,-1),(1,-1,0))
    sampler = {tuple(sign(dot(l,p)) for l in axes) for p in arrangement_samples(axes)}
    mesh = {tuple(sign(dot(l,(x,y,z))) for l in axes)
            for z in range(1,7) for x in range(-12,13) for y in range(-12,13)}
    # Four vertices (one triple), thirteen open edges/rays and ten faces.
    assert len(sampler) == 27 and sampler == mesh
    old = ((0,0,1),(2,0,1),(0,2,1),(1,1,1))
    for k in (2,3):
        assert insert_anywhere(old,k,1) and insert_anywhere(old,k,2) is None
    print("all 27 dual cells reproduced; unrestricted carrier maxima for 2/3 insertions: 1/1")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--small-only",action="store_true")
    args = parser.parse_args()
    check_small()
    check_carriers()
    if not args.small_only:
        check_old()
