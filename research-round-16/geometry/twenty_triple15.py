"""Close the three-collinear completion of 20 retained points by the thin-star census."""
from collections import Counter
from itertools import combinations, product

from audit_low_usefulness import BASE, OLD_SIGNS, LINES, OLD, ON, RICH, meet, side
from collinear_insert15 import imbalance
from collinear_twenty15 import hard_capacity, minimum_off
from four_triples import cross
from twenty_general15 import incidence


def required(d):
    hard,_=hard_capacity(d)
    limits=set()
    for i,ids in enumerate(ON):
        order=[x for x in ids if x!=d]
        delta=minimum_off(BASE[i]-OLD_SIGNS[d][i],3)
        length=len(order)+3
        for fresh in combinations(range(length),3):
            tails={j for j in range(length) if abs(2*j+1-length)>delta}
            old=[j for j in range(length) if j not in fresh]
            u=sum(j in tails and p in hard for j,p in zip(old,order))
            v=len(tails.intersection(fresh))
            n=max(3-v,(4-v+1)//2)
            limits.add((14-u+n+1)//2)
    assert min(limits)>=7
    # A nonrich carrier serves at most two hard and new pivots combined,
    # even when it contains just one retained point or no retained points.
    assert min((14-u+max(3-v,(4-v+1)//2)+1)//2
               for u in range(3) for v in range(3-u))>=8


def catalogue():
    pts,rich,thin=incidence()
    origin=(0,0,1)
    hubs={i for i,r in enumerate(rich) if len(r)>1}
    rlines={l for l in LINES if not side(l,origin)}
    assert len(rlines)==3 and all(l in [LINES[i] for i in RICH] for l in rlines)
    by_arm={i:[] for i in range(len(LINES)) if i not in RICH}
    for v,(r,t) in enumerate(zip(rich,thin)):
        if r:
            for l in t:by_arm[l].append(v)
    result=set()
    counts=Counter()
    for c,(r,t) in enumerate(zip(rich,thin)):
        if len(r)!=1 or len(t)<2:continue
        for k in (2,3):
            for arms in combinations(t,k):
                for leaves in product(*(by_arm[l] for l in arms)):
                    ids=tuple(leaves)+(pts.index(origin),) if k==2 else tuple(leaves)
                    if len({c,*ids})!=4:continue
                    if sum(i in hubs for i in ids)!=1:continue
                    if k==3 and any(pts[i]==origin for i in ids):continue
                    used=set().union(*(rich[i] for i in (c,*ids)))
                    if len(used)<8-k:continue
                    axis=cross(pts[ids[0]],pts[ids[1]])
                    if side(axis,pts[ids[2]]) or not side(axis,pts[c]):continue
                    if axis in [LINES[i] for i in RICH]:continue
                    result.add(tuple(sorted((c,*ids))))
                    counts[k]+=1
    return pts,sorted(result),counts


def main():
    for d in (0,1,2,3,4,5,7):required(d)
    points,sets,counts=catalogue()
    print("thin arms 2 or 3, indexed collinear-leaf stars",sorted(counts.items()),
          "distinct placements",len(sets))
    for d in (0,1,2,3,4,5,7):
        old=tuple(p for i,p in enumerate(OLD) if i!=d)
        for ids in sets:
            extra=tuple(points[i] for i in ids)
            assert imbalance(old+extra)<=1,(d,extra)
        print("deleted",d,"successful real placements 0")


if __name__=="__main__":
    main()
