"""Exact old-line sidedness on the finite set forced for a 21+5 extension."""
from itertools import combinations
from math import comb
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-8/geometry'))
from cover15 import configurations, rich_data
from extend15 import line_scores


def near_cliques(chosen, next_id, missing, incidence):
    if len(chosen)==5:
        if all(sum(not incidence[t].isdisjoint(incidence[u]) for u in chosen if u!=t)>=2 for t in chosen):
            yield chosen
        return
    for j in range(next_id,len(incidence)-4+len(chosen)):
        cost=sum(incidence[j].isdisjoint(incidence[i]) for i in chosen)
        if cost+missing<=3:
            yield from near_cliques(chosen+(j,),j+1,missing+cost,incidence)


def main():
    points=configurations()[1]
    lines,candidates,inc=rich_data(points)
    if '--coordinates' in sys.argv:
        from math import lcm
        for x,y in [*points,*candidates]:
            z=lcm(x.denominator,y.denominator)
            print(int(x*z),int(y*z),z)
        return
    scores=line_scores(points)
    signed=[]
    for (a,b,c),s in scores.items():
        values=[a*x+b*y+c for x,y in candidates]
        signed.append((s,[(v>0)-(v<0) for v in values]))
    if '--table' in sys.argv:
        print(len(candidates),len(signed))
        for s,sign in signed: print(s,*sign)
        return
    tested=survive=0
    hist={}
    for xs in near_cliques((),0,0,inc):
        tested+=1
        best=min(abs(s+sum(row[i] for i in xs)) for s,row in signed)
        hist[best]=hist.get(best,0)+1
        if best>=3:
            augmented=[*points,*(candidates[i] for i in xs)]
            full=min(abs(d) for d in line_scores(augmented).values())
            if full>=3:
                print('example',xs,full);survive+=1
    print('candidate subsets',comb(len(inc),5),'min-degree 2 and at least 7 rich pairs',tested)
    print('minimum imbalance over old lines',sorted(hist.items()),'surviving full criterion',survive)
    assert survive==0

if __name__=='__main__': main()
