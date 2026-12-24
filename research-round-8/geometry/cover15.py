"""Reduce five arbitrary new real points to intersections of three-rich old lines."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from collections import Counter
import sys

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-7/geometry'))
from pivots15 import lines, may_cover, configurations


def cross(a,b):
    A,B,C=a; D,E,F=b
    det=A*E-B*D
    if det: return ((B*F-C*E)/det,(C*D-A*F)/det)


def rich_data(pts):
    result=[]
    for ids,score in lines(pts):
        if len(ids)<3: continue
        (x,y),(u,v)=pts[ids[0]],pts[ids[1]]
        a,b,c=y-v,u-x,x*v-y*u
        p=a or b
        result.append((a/p,b/p,c/p))
    rich=tuple(sorted(result))
    candidates=sorted({p for a,b in combinations(rich,2) if (p:=cross(a,b)) is not None}-set(pts))
    incidence=[frozenset(j for j,(a,b,c) in enumerate(rich) if a*x+b*y+c==0)
               for x,y in candidates]
    return rich,candidates,incidence


if __name__=='__main__':
    pts=configurations()[1]; ld=lines(pts)
    U=set(range(len(pts)))-set.union(*(may_cover(ids,d,r,5) for ids,d in ld for r in (0,1)))
    assert len(U)==15
    cap=[]
    for r in range(2,6):
        # A line with only one old point contributes at most one when r>=4.
        cap.append(max(int(r>=4),max(len(U & may_cover(ids,d,r,5)) for ids,d in ld)))
    assert cap==[2,2,3,2]
    rich,verts,incidence=rich_data(pts)
    print('old points requiring 2+ new on a pivot line', sorted(U))
    print('max. such points per line for r=2,3,4,5',cap)
    print('old lines with 3+ old points:',len(rich),'external intersections:',len(verts),
          'incidence degrees',sorted(Counter(map(len,incidence)).items()))
