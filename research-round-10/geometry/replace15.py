"""Exact finite pivot and concurrency certificates for every zero-, one-, or two-point deletion."""
from collections import Counter
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations
from math import gcd
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"research-round-7/geometry"))
from pivots15 import configurations, lines, may_cover

def cross(a,b):
    x,y,z = a
    u,v,w = b
    return (y*w-z*v,z*u-x*w,x*v-y*u)

def normalized(v):
    d = reduce(gcd,v)
    if next(x for x in v if x) < 0:
        d = -d
    return tuple(x//d for x in v)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def int_certificate(old_lines,old_ids,k):
    potential = [[] for _ in range(k+1)]
    for order,positive,negative in old_lines:
        ids = [p for p in order if p in old_ids]
        if len(ids) < 2:
            continue
        score = len(positive & old_ids)-len(negative & old_ids)
        for r in range(k+1):
            possible = set()
            for idx,point in enumerate(ids):
                # Choose the number of the r new collinear points before the pivot,
                # and the number of the k-r off-line points on the positive side.
                ray = 2*idx+1-len(ids)
                for a in range(r+1):
                    jump = abs(ray+2*a-r)
                    if any(3 <= abs(score+2*b-(k-r)) < jump for b in range(k-r+1)):
                        possible.add(point)
                        break
            potential[r].append(possible)
    hard = old_ids-set().union(*potential[0],*potential[1])
    caps = tuple(max(int(r>=4),*(len(hard & row) for row in potential[r])) for r in range(2,k+1))
    return hard,caps

def rational_certificate(rows,dead,k):
    rows = [([i for i in order if i not in dead],score-sum(signs[i] for i in dead))
            for order,score,signs in rows]
    rows = [(ids,score) for ids,score in rows if len(ids)>=2]
    hard = set(range(21))-dead-set().union(*(may_cover(ids,d,r,k) for ids,d in rows for r in (0,1)))
    caps = tuple(max(int(r>=4),*(len(hard & may_cover(ids,d,r,k)) for ids,d in rows)) for r in range(2,k+1))
    return hard,caps

if __name__ == "__main__":
    source = (ROOT/"research-round-6/geometry/OldLines15.lean").read_text()
    points = [tuple(map(int,p)) for p in re.findall(r"⟨(-?\d+),(-?\d+),(\d+)⟩",source)]
    published = configurations()[1]
    assert [(Q(x,z),Q(y,z)) for x,y,z in points] == published
    eqs = {normalized(cross(a,b)) for a,b in combinations(points,2)}
    int_rows = []
    rich = set()
    for e in eqs:
        vals = [dot(e,p) for p in points]
        order = [i for i,v in enumerate(vals) if not v]
        # On any affine line, lexicographic order of its points is a ray order.
        assert order == sorted(order,key=published.__getitem__)
        int_rows.append((order,{i for i,v in enumerate(vals) if v>0},{i for i,v in enumerate(vals) if v<0}))
        if len(order)>=3:
            rich.add(e)
    intersections = {normalized(cross(a,b)) for a,b in combinations(rich,2) if cross(a,b)[2]}
    intersections -= {normalized(p) for p in points}
    degrees = {p:sum(dot(e,p)==0 for e in rich) for p in intersections}
    exceptional = [p for p,d in degrees.items() if d>=3]
    print("rich lines",len(rich),"external finite intersections by degree",sorted(Counter(degrees.values()).items()),
          "exceptional homogeneous coordinate",exceptional)
    assert len(rich)==18 and Counter(degrees.values())=={2:75,3:1}
    rational_rows = []
    for ids,d in lines(published):
        (x,y),(u,v)=published[ids[0]],published[ids[1]]
        a,b,c=y-v,u-x,x*v-y*u
        scale=a or b
        vals=[(a*s+b*t+c)/scale for s,t in published]
        rational_rows.append((ids,d,[(z>0)-(z<0) for z in vals]))
    for omissions,k in [(0,3),(1,4),(2,5),(0,5)]:
        hist=Counter()
        for deleted in combinations(range(21),omissions):
            dead=set(deleted)
            hard,caps = int_certificate(int_rows,set(range(21))-dead,k)
            assert (hard,caps) == rational_certificate(rational_rows,dead,k)
            hist[len(hard),caps]+=1
        print("omissions",omissions,"new",k,"(required pivots, capacities), number:",sorted(hist.items()))
        if k==3:
            assert min(n for n,_ in hist)>=15 and all(c[0]<=2 and c[1]<=2 for n,c in hist)
        elif k==4:
            assert all(n>=14 and all(i<=b for i,b in zip(c,(2,2,3))) for n,c in hist)
        else:
            assert all(n>=13 and all(i<=b for i,b in zip(c,(2,2,3,3))) for n,c in hist)
