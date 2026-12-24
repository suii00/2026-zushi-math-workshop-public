"""Exact triangular model of the top of Shirakawa--Horiyama--Uehara, Fig. 4."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
N = 84  # coordinates in units of 1/84, with positive y outward above the belt
H = N // 2
SLOPE = F(185,252)
# Each 1/42 square is cut from its center to its four corners.
CORNERS = ((0,0), (2,0), (2,2), (0,2))


def vertices(i, j, k):
    return ((2*i+1, 2*j+1),
            (2*i+CORNERS[k][0], 2*j+CORNERS[k][1]),
            (2*i+CORNERS[(k+1)%4][0], 2*j+CORNERS[(k+1)%4][1]))


def faces():
    return [(i,j,k) for j in range(21) for i in range(42) for k in range(4)]


def raster_masks(pdf):
    from pypdf import PdfReader
    page = PdfReader(pdf).pages[6]
    (picture,) = page.images
    pixels = picture.image.convert('L')
    assert pixels.size == (1013,447)
    shades = {}
    for face in faces():
        tri = vertices(*face)
        # The other thin drawing lines are dark. Three full periods give the
        # underlying fill when at least one copy is clear of these lines.
        x=round(F(2*sum(p[0] for p in tri),3))
        y=round(F(2*sum(p[1] for p in tri),3))
        shades[face] = max(pixels.getpixel((offset+x,141-y)) for offset in (336,504,672))
    assert max(s for s in shades.values() if s<195)<=180
    assert min(s for s in shades.values() if s>=195)>=211
    return [sum(1<<k for k in range(4) if shades[i,j,k]<195)
            for j in range(21) for i in range(42)]


def canonical(tri):
    return tuple(sorted(tri))


def edges(tri):
    return [canonical((tri[i],tri[(i+1)%3])) for i in range(3)]


def boundary_edge(e):
    # Horizontal periods are identified, but do not reduce the endpoints
    # separately, which could turn a length-two edge across the cut into a chord.
    shift = e[0][0]//N*N
    return canonical([(x-shift,y) for x,y in e])


def verify_gluings(tile):
    cylinder = {canonical(vertices(*f)) for f in faces()}
    top = {canonical(vertices(*f)) for f in tile}
    copies = Counter()
    rotated = top
    for _ in range(4):
        copies.update(rotated)
        rotated = {canonical([(N-y,x) for x,y in tri]) for tri in rotated}
    assert len(copies)==42**2*4 and set(copies.values())=={1}
    def half(tri, t):
        out=[(t-x,H-y) for x,y in tri]
        shift=min(p[0] for p in out)//N*N
        return canonical([(x-shift,y) for x,y in out])
    # All possible half-turn horizontal shifts on the 1/42 grid.
    allowed=[t for t in range(0,N,2) if {half(tri,t) for tri in top}==cylinder-top]
    assert allowed==[10]
    boundary = Counter(boundary_edge(e) for tri in top for e in edges(tri))
    seam = {e for e,n in boundary.items() if n==1 and not (e[0][1]==e[1][1] in (0,H))}
    paired = {e:boundary_edge(half(e,10)) for e in seam}
    assert set(paired.values()) == seam and all(paired[f]==e for e,f in paired.items())
    fixed = sorted(e for e,f in paired.items() if e==f)
    centers = {((x+y)% (2*N),u+v) for (x,u),(y,v) in fixed}
    # Fixed points may be a shared endpoint of two exchanged edges.
    points = {((x%N),y) for edge in seam for x,y in edge}
    cone = {(x,y) for x,y in points if (2*x-10)%N==0 and 2*y==H}
    print('upper cover',len(top),'x 4 =',len(copies),'triangles')
    print('half-turn x shift in 1/84 units',allowed,'seam edges',len(seam),
          'self-paired edge midpoints (1/168)',sorted(centers),'fixed vertices (1/84)',sorted(cone))
    assert centers | {(2*x,2*y) for x,y in cone} == {(10,42),(94,42)}


def cut_samples(tile, lo=F(5,8), hi=F(13,20)):
    # Coordinates in the lower-strip system of round 3 have global y=-1-y_top.
    # Convert all cutting-line coordinates to integers with one fixed scale.
    unit=252*N
    def at(p): return 252*p[0]-185*p[1]-185*N
    periods=range(0,7)  # the cuts have positive x and x < 6 throughout this range
    neighbors=defaultdict(list)
    spans=[]
    anchors=[]
    critical={lo,hi}
    for p in periods:
        for i,j,k in sorted(tile):
            tri=vertices(i+42*p,j,k)
            values=[at(v) for v in tri]
            low,high=min(values),max(values)
            if high<=lo*unit or low>=(4+hi)*unit: continue
            ident=len(spans);spans.append((low,high))
            for z in values:
                x=F(z,unit)%1
                if lo<x<hi:critical.add(x)
            for e in edges(tri):
                neighbors[e].append(ident)
                if e[0][1]==e[1][1]==0:anchors.append((e,ident))
    graph=[[] for _ in spans]
    for e,inc in neighbors.items():
        if len(inc)==2:
            u,v=inc
            pair=sorted(at(x) for x in e)
            graph[u].append((v,*pair));graph[v].append((u,*pair))
    def disconnected(a):
        l,r=a.numerator*unit,(a.numerator+4*a.denominator)*unit
        d=a.denominator
        def survives(z,t): return d*t>l and d*z<r
        reachable={i for e,i in anchors if survives(*sorted(at(x) for x in e))}
        pending=list(reachable)
        for u in pending:
            for v,z,t in graph[u]:
                if v not in reachable and survives(z,t):
                    reachable.add(v);pending.append(v)
        return sum(survives(z,t) for z,t in spans)-len(reachable)
    points=sorted(critical)
    samples=sorted(set(points)|{(a+b)/2 for a,b in zip(points,points[1:])})
    values=[(a,disconnected(a)) for a in samples]
    print('upper cut disconnected faces across endpoints and open intervals:',sorted(Counter(v for a,v in values).items()))
    return values


if __name__=='__main__':
    saved=''.join((HERE/'upper16.hex').read_text().splitlines())
    assert len(saved)==42*21
    masks=[int(c,16) for c in saved]
    if len(sys.argv)>1:
        assert raster_masks(sys.argv[1])==masks
        print('all 3528 labels match the brightest of the three corresponding PDF samples')
    tile={f for f in faces() if masks[f[0]+42*f[1]]&(1<<f[2])}
    verify_gluings(tile)
    samples=cut_samples(tile)
    print('nonzero cut results:', [(str(a),v) for a,v in samples if v])
    assert all(v==0 for a,v in samples)
