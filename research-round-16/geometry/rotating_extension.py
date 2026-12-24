"""Determine the worst imbalance after adding a 120-degree orbit to Table 3."""
from collections import defaultdict
from fractions import Fraction
from functools import cmp_to_key, lru_cache
from itertools import combinations
from math import gcd, isqrt
from four_triples import OLD, LINES, RICH, ROWS, cross, dot, sign, primitive

ORIGIN = (0, 0, 1)


def rotate(p):
    x, y, z = p
    return primitive((-x + y, -3*x - y, 2*z))


def orbit(p):
    return p, rotate(p), rotate(rotate(p))


def minimum(p):
    pts = OLD + orbit(p)
    if len(set(pts)) != 24:
        raise ValueError("need three distinct new points")
    determined = {cross(a,b) for a,b in combinations(pts,2)}
    return min(abs(sum(sign(dot(l,q)) for q in pts)) for l in determined)


# A finite real root is either a rational or one of two ordered roots
# of a primitive irreducible quadratic. This representation identifies
# coincident events from different determinants before any sorting.
def roots(a,b,c):
    if not a:
        return [] if not b else [(Fraction(-c,b), True)]
    d = b*b-4*a*c
    if d < 0:
        return []
    k = isqrt(d)
    if k*k == d:
        if k == 0:
            return [(Fraction(-b,2*a), False)]
        return [(Fraction(-b-k,2*a), True), (Fraction(-b+k,2*a), True)]
    scale = gcd(gcd(a,b),c)
    if a < 0:
        scale = -scale
    key = (a//scale, b//scale, c//scale)
    return [(key + (-1,), True), (key + (1,), True)]


@lru_cache(None)
def enclose(root, bits):
    if isinstance(root, Fraction):
        return root,root
    a,b,c,s = root
    unit = 1 << bits
    d = b*b - 4*a*c
    k = isqrt(d*unit*unit)
    x = Fraction(-b*unit+s*k, 2*a*unit)
    y = Fraction(-b*unit+s*(k+1), 2*a*unit)
    return min(x,y),max(x,y)


def compare(x,y):
    if x==y:
        return 0
    bits=8
    while True:
        xl,xh=enclose(x,bits)
        yl,yh=enclose(y,bits)
        if xh<=yl:
            return -1
        if yh<=xl:
            return 1
        bits *= 2


def signed_area(p,q,r):
    x,y,z=p
    u,v,w=q
    a,b,c=r
    return (y*w-z*v)*a + (z*u-x*w)*b + (x*v-y*u)*c


def moving_points(p,q,t):
    # p+t(q-p) with constant positive homogeneous denominator.
    x,y,z=p
    u,v,w=q
    a,b,c=(x*w+t*(u*z-x*w), y*w+t*(v*z-y*w), z*w)
    return OLD+((a,b,c),(-a+b,-3*a-b,2*c),(-a-b,3*a-b,2*c))


def sweep(i):
    ids = ROWS[i][0]
    p,q = OLD[ids[0]],OLD[ids[1]]
    samples = [moving_points(p,q,t) for t in (0,1,-1)]
    pairs = list(combinations(range(24),2))
    index = {pair:j for j,pair in enumerate(pairs)}
    scores = [0]*len(pairs)
    events = defaultdict(list)

    def add(triple, value):
        a,b,c = triple
        scores[a] += value
        scores[b] -= value
        scores[c] += value

    for u,v,w in combinations(range(24),3):
        c,plus,minus = (signed_area(pts[u],pts[v],pts[w]) for pts in samples)
        a,b=(plus+minus)//2-c,(plus-minus)//2
        assert a+b+c == plus and a-b+c == minus
        start = sign(a) if a else -sign(b) if b else sign(c)
        triple=index[u,v], index[u,w], index[v,w]
        add(triple,start)
        # For a simple-root determinant, the sign just to the left
        # of its second root is opposite to its initial sign.
        for key, flip in sorted(roots(a,b,c),key=cmp_to_key(lambda x,y:compare(x[0],y[0]))):
            events[key].append((triple,start,flip))
            if flip:
                start=-start
    high = min(map(abs,scores))
    ordered = sorted(events,key=cmp_to_key(compare))
    for r in ordered:
        for triple,left,_ in events[r]:
            add(triple,-left)
        high = max(high,min(map(abs,scores)))
        for triple,left,flip in events[r]:
            add(triple,-left if flip else left)
        high = max(high,min(map(abs,scores)))
    return len(ordered), high


def main():
    assert {rotate(p) for p in OLD} == set(OLD)
    assert all(orbit(p)[2] != p for p in OLD)
    frozen=set()
    for i,line in enumerate(LINES):
        j,k=ROWS[i][0][:2]
        rotated=cross(rotate(OLD[j]),rotate(OLD[k]))
        p=cross(line,rotated)
        if p and p[2] and p not in OLD and p!=ORIGIN:
            frozen.add(p)
    finite_max=max(minimum(p) for p in frozen)
    tallies=[sweep(i) for i in RICH]
    print("fixed candidates from two old and two new points",len(frozen),"maximum",finite_max)
    print("rich lines",len(tallies),"total real cuts",sum(n for n,_ in tallies))
    print("maximum on all rich-line cuts and intervals",max(m for _,m in tallies))
    assert finite_max<=1 and all(high<=1 for _,high in tallies)
    # Find a small exact witness for the converse bound. The bound itself
    # concerns all real orbit generators and was checked above.
    sample=min((p for p in frozen if minimum(p)==1),key=lambda p:(max(map(abs,p)),p))
    print("sharp orbit",orbit(sample),"minimum",minimum(sample))


if __name__=="__main__":
    main()
