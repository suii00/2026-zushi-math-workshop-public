"""Exact cut topology and the four-center orbit of the finite model in Figure 4."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import sys

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "research-round-3/graphs-geometry"))
sys.path.insert(0, str(REPO / "research-round-4/geometry"))
import lower16
import upper16

# Integer coordinates, one cube edge = 84; Cartesian y increases upwards.
N = 84
LOW = (F(2*N)+F(11*N,24), F(-N,4))
HIGH = (F(3*N)+F(47*N,84), F(5*N,4))
VX,VY = HIGH[0]-LOW[0],HIGH[1]-LOW[1]
SLOPE = VX/VY
LEFT = LOW[0] - SLOPE*LOW[1] - 2*N
assert SLOPE == F(185,252) and F(5,8) <= LEFT/N <= F(13,20)


def material():
    masks=''.join((upper16.HERE/'upper16.hex').read_text().split())
    for copy in range(-1,7):
        xoff = copy*N
        for i,j,k in upper16.faces():
            if int(masks[42*j+i],16) & (1<<k):
                poly = [(x+xoff,N+y) for x,y in upper16.vertices(i,j,k)]
                yield subdivide_belt(poly)
        for i,j in sorted(lower16.TILE):
            x,y = xoff+7*i,-7*j
            yield subdivide_belt([(x,y),(x,y-7),(x+7,y-7),(x+7,y)])
        yield subdivide_belt([(xoff,0),(xoff+N,0),(xoff+N,N),(xoff,N)])


def subdivide_belt(poly):
    # Give the three meshes identical vertices along the shared belt boundaries.
    out = []
    for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1]):
        out.append((x,y))
        if y==v and y in (0,N) and x!=u:
            d = 1 if u>x else -1
            out.extend((z,y) for z in range(x+d,u,d))
    return out


@lru_cache(None)
def side(p):
    return p[0]-SLOPE*p[1]


def clip(poly,cut,sign):
    out = []
    if not poly: return out
    for a,b in zip(poly,poly[1:]+poly[:1]):
        h,k=sign*(side(a)-cut),sign*(side(b)-cut)
        if h>=0: out.append(a)
        if h*k<0:
            t=F(h,h-k)
            out.append(tuple(x+t*(y-x) for x,y in zip(a,b)))
    return out


def connected(graph):
    visited=set()
    count=0
    for s in graph:
        if s in visited: continue
        count+=1
        frontier=[s]
        visited.add(s)
        for u in frontier:
            for v in graph[u]:
                if v not in visited:
                    frontier.append(v)
                    visited.add(v)
    return count


def cap_checks():
    masks=''.join((upper16.HERE/'upper16.hex').read_text().split())
    tile={f for f in upper16.faces() if int(masks[42*f[1]+f[0]],16)&(1<<f[2])}
    upper16.verify_gluings(tile)
    lower16.local_gluings()
    assert 2*LOW[0]%N == F(11*N,12) and 2*HIGH[0]%N == 10
    # No material from both neighboring cap sectors spans a vertical cube seam.
    seam=Counter()
    for poly in material():
        for a,b in zip(poly,poly[1:]+poly[:1]):
            if a[0]==b[0]==N and (min(a[1],b[1])>=N or max(a[1],b[1])<=0):
                seam[tuple(sorted((a,b)))]+=1
    assert all(count==1 for count in seam.values())
    assert LOW[0]-SLOPE*LOW[1]==HIGH[0]-SLOPE*HIGH[1]==LEFT+2*N


def disk():
    incidence=defaultdict(list)
    area2=0; faces=0
    for uncut in material():
        poly=clip(clip(uncut,LEFT,1),LEFT+4*N,-1)
        if len(poly)<3: continue
        boundary=list(zip(poly,poly[1:]+poly[:1]))
        area=abs(sum(x*v-u*y for (x,y),(u,v) in boundary))
        if not area: continue
        assert len(set(poly))==len(poly)
        area2+=area
        for a,b in boundary:
            incidence[tuple(sorted((a,b)))].append(faces)
        faces+=1
    assert area2==12*N*N
    facegraph={i:[] for i in range(faces)}
    boundary=defaultdict(list)
    for (a,b),cells in incidence.items():
        if len(cells)==2:
            u,v=cells
            facegraph[u].append(v); facegraph[v].append(u)
        else:
            assert len(cells)==1
            boundary[a].append(b); boundary[b].append(a)
    vcount=len({p for e in incidence for p in e})
    chi=vcount-len(incidence)+faces
    print("cut intercept:",LEFT/N,"face counts V,E,F:",vcount,len(incidence),faces,
          "Euler characteristic",chi,"area",area2/(2*N*N))
    print("face components",connected(facegraph),"boundary components",connected(boundary),
          "boundary degrees",dict(Counter(map(len,boundary.values()))))
    assert connected(facegraph)==connected(boundary)==chi==1
    assert all(len(n)==2 for n in boundary.values())


def angles_and_lengths():
    # Rotate a copy about each jagged cap center. Their product is translation 2v.
    # The strip may be slid by t*v when attaching its neighbor across the straight cut.
    vx,vy=VX/N,VY/N
    v2=vx*vx+vy*vy
    t=1-4*vx/v2
    wx,wy=2+t*vx/2,t*vy/2  # half of (4,0) + t*v
    assert vx*wx+vy*wy == v2/2
    assert abs(vx*wy-vy*wx)==3
    w2=wx*wx+wy*wy
    assert w2==(wx-vx)**2+(wy-vy)**2 == v2/4+9/v2
    assert 0<v2<2*w2 and v2!=w2  # The three face angles are acute.
    print("half periods v =",vx,vy,"w =",wx,wy,"shift t =",t)
    print("three opposite edge pairs squared:",v2,w2,w2,
          "ordinary lengths:",float(v2)**0.5,float(w2)**0.5,float(w2)**0.5)


if __name__ == "__main__":
    cap_checks()
    disk()
    angles_and_lengths()
