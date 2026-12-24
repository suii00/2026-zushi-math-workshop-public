"""Necessary sign-changing line certificates for an even real point set."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from collections import Counter
import sys

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-4/geometry'))
from extend15 import configurations, line_scores


def lines(points):
    out=[]
    for line,score in line_scores(points).items():
        a,b,c=line
        # Sorting by the linear coordinate parallel to this line orders its rays.
        ids=sorted((i for i,(x,y) in enumerate(points) if a*x+b*y+c==0),
                   key=lambda i: b*points[i][0]-a*points[i][1])
        out.append((ids,score))
    return out


def may_cover(ids,score,r,k,d=3):
    # Upper bound over placing the r collinear points and the other k-r points.
    # A point must have strict |ray difference| > |off-line imbalance|.
    best=min((abs(score+2*l-(k-r)) for l in range(k-r+1)
              if abs(score+2*l-(k-r))>=d),default=10**6)
    return {j for t,j in enumerate(ids) if abs(2*t-len(ids)+1)+r>best}


if __name__=='__main__':
    pts=configurations()[1]
    old=lines(pts)
    for k in [1,3,5]:
        layers=[]
        for r in range(k+1):
            cover=[may_cover(ids,score,r,k) for ids,score in old]
            layers.append(set.union(set(),*cover))
        print('added',k,'possible pivots on old lines with EXACT new incidence r:',*[len(a) for a in layers])
        print('already possible off new incidences',sorted(layers[0]))
    # In 24-point case even all three points on one line with just P_old never suffice.
