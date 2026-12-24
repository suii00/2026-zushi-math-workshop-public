"""Exclude six new points in general position after any three deletions."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"research-round-7/geometry"))
from pivots15 import configurations, lines, may_cover

POINTS = configurations()[1]
ROWS = []
for ids,score in lines(POINTS):
    (x,y),(u,v) = POINTS[ids[0]],POINTS[ids[1]]
    a,b,c = y-v,u-x,x*v-y*u
    scale = a or b
    eq = (a/scale,b/scale,c/scale)
    vals = [(a*s+b*t+c)/scale for s,t in POINTS]
    ROWS.append((ids,score,tuple((w>0)-(w<0) for w in vals),eq))


@lru_cache(None)
def pivot_ranks(s,d,r):
    return may_cover(range(s),d,r,6)


def profiles(dead):
    hard = set(range(21))-set(dead)
    options = []
    active = []
    for i,(old,score,sign,eq) in enumerate(ROWS):
        order = [j for j in old if j not in dead]
        s=len(order)
        if s<2: continue
        d=score-sum(sign[j] for j in dead)
        active.append((i,d))
        for r in (0,1):
            hard.difference_update(order[t] for t in pivot_ranks(s,d,r))
        if s>=3:
            options.append((i,{order[t] for t in pivot_ranks(s,d,2)}))
    options=[(i,ids&hard) for i,ids in options]
    return hard,options,active


def matchings(left,rows,selected=()):
    if not left:
        yield tuple(sorted(selected))
        return
    pivot=min(left,key=lambda p:sum(p in s and s<=left for i,s in rows))
    for i,s in rows:
        if pivot in s and s<=left:
            yield from matchings(left-s,rows,selected+(i,))


@lru_cache(None)
def crossing(i,j):
    a,b,c=ROWS[i][3]
    d,e,f=ROWS[j][3]
    det=a*e-b*d
    if det: return ((b*f-c*e)/det,(c*d-a*f)/det)


@lru_cache(None)
def free_samples(i):
    # All old-line signs are constant on each open interval of this line.
    points=sorted({v for j in range(len(ROWS)) if j!=i and (v:=crossing(i,j))})
    a,b=points[0],points[-1]
    return set(points+[ ((u+s)/2,(v+t)/2) for (u,v),(s,t) in zip(points,points[1:])]+
               [(2*a[0]-b[0],2*a[1]-b[1]),(2*b[0]-a[0],2*b[1]-a[1])])


@lru_cache(None)
def feasible_shapes(chosen):
    pairings={}
    for j,k in combinations(range(6),2):
        p=crossing(chosen[j],chosen[k])
        if p is not None and p not in POINTS:
            pairings.setdefault(p,set()).update((j,k))
    cases=[]
    for n in (5,6):
        for selected in combinations(pairings,n):
            degree=[0]*6
            for p in selected:
                for l in pairings[p]:
                    degree[l]+=1
            if max(degree)>2 or sum(2-d for d in degree)!=6-n:
                continue
            free=chosen[degree.index(1)] if n==5 else None
            cases.append((selected,free))
    return cases


@lru_cache(None)
def signs(p):
    x,y=p
    vals=[a*x+b*y+c for _,_,_,(a,b,c) in ROWS]
    return tuple((v>0)-(v<0) for v in vals)


def old_lines_can_survive(vertices,free,active):
    added=[signs(p) for p in vertices]
    scores=[(l,d+sum(z[l] for z in added)) for l,d in active]
    if free is None:
        return all(abs(d)>=3 for l,d in scores)
    if any(abs(d)<2 for l,d in scores):return False
    # Including representatives already occupied only enlarges the feasible test.
    return any(all(abs(d+signs(p)[l])>=3 for l,d in scores) for p in free_samples(free))


if __name__=="__main__":
    sizes=Counter()
    covers=Counter()
    shapes=Counter()
    survivors=[]
    for dead in combinations(range(21),3):
        hard,options,active=profiles(dead)
        sizes[len(hard)]+=1
        assert all(len(s)<=2 for _,s in options) and len(hard)>=12
        if len(hard)>12: continue
        matches=list(matchings(hard,[(i,s) for i,s in options if len(s)==2]))
        covers[len(matches)]+=1
        for chosen in matches:
            for vertices,free in feasible_shapes(chosen):
                shapes["one free" if free is not None else "all intersections"]+=1
                if old_lines_can_survive(vertices,free,active):
                    survivors.append((dead,chosen,vertices,free))
    print("all 1330 deletions by hard count",sorted(sizes.items()))
    print("12 hard points: number of six-line covers, count",sorted(covers.items()))
    print("six-point placement patterns before testing old lines",sorted(shapes.items()))
    print("patterns allowing all old-line imbalances at least 3:",len(survivors))
    assert len(survivors)==1
    dead,chosen,new,free=survivors[0]
    assert free is None
    full=[p for i,p in enumerate(POINTS) if i not in dead]+list(new)
    from extend15 import line_scores
    scores=line_scores(full)
    line=min(scores,key=lambda l:abs(scores[l]))
    print("unique survivor: deleted zero-based old indices",dead,"six new",[[str(x),str(y)] for x,y in new])
    print("full-configuration minimum imbalance",abs(scores[line]),"witness coefficients",*[str(c) for c in line])
    assert abs(scores[line])<=2
