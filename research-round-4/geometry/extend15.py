"""Exact obstructions to modifying two published planar point configurations."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import lcm
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'research-round-3/graphs-geometry'))
from chart15 import SEEDS, crossing, orbit


def configurations():
    alon={(-4,0),(-2,0),(0,0),(1,1),(2,0),(2,2),(3,-1),(3,3),(4,-2)}
    alon.update(crossing(a,b) for a,b in combinations([(1,3,0),(1,0,-2),(1,-3,2)],2))
    return (sorted(tuple(map(F,p)) for p in alon),
            sorted(frozenset().union(*(orbit(tuple(map(F,p))) for p in SEEDS))))


def line_scores(points):
    lines={}
    for (x,y),(u,v) in combinations(points,2):
        a,b,c=y-v,u-x,x*v-y*u
        pivot=a or b
        line=tuple(t/pivot for t in (a,b,c))
        if line not in lines:
            signs=[line[0]*s+line[1]*t+line[2] for s,t in points]
            lines[line]=sum((v>0)-(v<0) for v in signs)
    return lines


def signed_lines(points):
    return [tuple(x*(1 if d>0 else -1) for x in line)
            for line,d in line_scores(points).items() if abs(d)==2]


def halfplane_certificate(lines):
    def det(a,b):
        return a[0]*b[1]-a[1]*b[0]
    for a,b,c in combinations(lines,3):
        weights=(det(b,c),det(c,a),det(a,b))
        if max(weights)<0:
            weights=tuple(-w for w in weights)
        constant=sum(w*x[2] for w,x in zip(weights,(a,b,c)))
        if min(weights)>0 and constant<0:
            assert all(sum(w*x[i] for w,x in zip(weights,(a,b,c)))==0 for i in (0,1))
            return (a,b,c),weights,constant
    raise ValueError('No three-line contradiction')


def representatives(lines):
    # A vertex for every 0-cell, an interior point of every edge/ray, and
    # small normal offsets on both sides of each edge/ray for the 2-cells.
    points=set()
    for a,b,c in lines:
        px,py=(0,-c/b) if b else (-c/a,0)
        cuts=sorted({-(x*px+y*py+z)/(x*b-y*a) for x,y,z in lines if x*b-y*a})
        intervals=[cuts[0]-1,*((u+v)/2 for u,v in zip(cuts,cuts[1:])),cuts[-1]+1]
        for t in cuts+intervals:
            u,v=px+t*b,py-t*a
            points.add((u,v))
            if t in intervals:
                limits=[abs((x*u+y*v+z)/(x*a+y*b)) for x,y,z in lines if x*a+y*b and x*u+y*v+z]
                step=min(limits+[1])/2
                points.update(((u+step*a,v+step*b),(u-step*a,v-step*b)))
    reps={}
    for u,v in sorted(points):
        signs=[a*u+b*v+c for a,b,c in lines]
        p=sum(1<<i for i,s in enumerate(signs) if s>0)
        n=sum(1<<i for i,s in enumerate(signs) if s<0)
        reps.setdefault((p,n),(u,v))
    return reps


def minimum(points):
    # Exact integer determinants; return immediately when an even split occurs.
    scale=lcm(*(c.denominator for point in points for c in point))
    pts=[tuple(int(scale*c) for c in p) for p in points]
    best=len(pts)
    for (x,y),(u,v) in combinations(pts,2):
        pos=neg=0
        for s,t in pts:
            d=(u-x)*(t-y)-(v-y)*(s-x)
            pos+=d>0
            neg+=d<0
        best=min(best,abs(pos-neg))
        if best==0: break
    return best


def three_point_trials(points,lines):
    reps=representatives(lines)
    full=(1<<len(lines))-1
    allowed=0
    score=Counter()
    for keys in combinations_with_replacement(reps,3):
        (p,n),(q,m),(r,s)=keys
        # Signed count strictly positive at every previously minimal line.
        good=(p&q)|(p&r)|(q&r)|(p&~(m|s))|(q&~(n|s))|(r&~(n|m))
        if good!=full: continue
        allowed+=1
        new=[reps[k] for k in keys]
        if len(set(points+new))!=len(points)+3: continue
        score[minimum(points+new)]+=1
    print('arrangement sign patterns',len(reps),'triples passing the old minimum lines',allowed,
          'distinct rational trial configurations by minimum:',sorted(score.items()))
    assert not any(k>=3 for k in score)


if __name__=='__main__':
    for points in configurations():
        lines=signed_lines(points)
        triple,weights,constant=halfplane_certificate(lines)
        print('initial points',len(points),'initial minimum',minimum(points),'lines with imbalance 2',len(lines))
        for l,w in zip(triple,weights):
            print('  heavy halfplane coefficients:',*[str(x) for x in l], 'weight', str(w))
        print('  weighted constant:',str(constant))
        scores=[minimum(points[:i]+points[i+1:]) for i in range(len(points))]
        assert set(scores)=={1}
        print('minimum after arbitrary single deletion: 1 for all',len(scores),'deletions')
        three_point_trials(points,lines)
