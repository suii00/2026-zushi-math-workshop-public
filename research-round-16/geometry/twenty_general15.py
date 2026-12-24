"""Enumerate the thin-secant graphs for four added points in general position."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product

from audit_low_usefulness import BASE, OLD_SIGNS, LINES, OLD, ON, RICH, meet, side
from collinear_insert15 import imbalance
from collinear_twenty15 import hard_capacity, minimum_off
from four_triples import cross

RICH_SET = set(RICH)
SHAPES = {
    "triangle+isolated": ((0,1),(1,2),(0,2)),
    "star": ((0,1),(0,2),(0,3)),
    "path": ((0,1),(1,2),(2,3)),
    "cycle": ((0,1),(1,2),(2,3),(0,3)),
    "triangle+leaf": ((0,1),(1,2),(0,2),(0,3)),
    "five": ((0,1),(0,2),(0,3),(1,2),(1,3)),
    "six": tuple(combinations(range(4),2)),
}


def capacity_check(d):
    hard,_ = hard_capacity(d)
    for i,indices in enumerate(ON):
        order = [p for p in indices if p!=d]
        if len(order)<2:
            continue
        for r in (1,2):
            floor = minimum_off(BASE[i]-OLD_SIGNS[d][i],r)
            length = len(order)+r
            for new in combinations(range(length),r):
                eligible = {j for j in range(length) if abs(2*j+1-length)>floor}
                slots = [j for j in range(length) if j not in new]
                covered = sum(j in eligible and p in hard for p,j in zip(order,slots))
                assert covered <= 2-int(bool(eligible.intersection(new)))


def incidence():
    data = defaultdict(set)
    for i,j in combinations(range(len(LINES)),2):
        p=meet(LINES[i],LINES[j])
        if p:
            data[p].update((i,j))
    points=sorted(data)
    rich=[frozenset(data[p]&RICH_SET) for p in points]
    thin=[frozenset(data[p]-RICH_SET) for p in points]
    return points,rich,thin


def catalogue():
    points,rich,thin=incidence()
    inventory=Counter((len(r),len(s)) for r,s in zip(rich,thin))
    print("external intersections by rich/thin degree", sorted(inventory.items()),flush=True)
    assert all(len(s)<=1 for r,s in zip(rich,thin) if len(r)>=2)
    assert all(not s for r,s in zip(rich,thin) if len(r)==3)
    assert all(not side(LINES[i],(0,0,1)) for i in rich[points.index((0,0,1))])
    by_line=defaultdict(set)
    for v,lines in enumerate(thin):
        for l in lines:by_line[l].add(v)

    @lru_cache(None)
    def pool(rr,ss):
        return {v for v in range(len(points)) if len(rich[v])==rr and len(thin[v])>=ss}

    @lru_cache(None)
    def neighbors(v):
        return set().union(*(by_line[l] for l in thin[v]))-{v}

    found=set()
    for name,edges in SHAPES.items():
        k=len(edges)
        graph=[{j for j in range(4) if tuple(sorted((j,v))) in edges} for v in range(4)]
        hits=set()
        for degrees in product(range(4),repeat=4):
            if sum(r>=2 for r in degrees)>1 or sum(degrees)-(3 in degrees)<8-k:
                continue
            if any(not pool(degrees[v],len(graph[v])) for v in range(4)):
                continue
            # With just three edges an isolated vertex must be the hub. In a
            # four-edge graph a degree-one vertex lacking rich incidence would
            # force a hub of degree at least two in the thin graph.
            assert all(degrees[v]+len(graph[v])>=2 for v in range(4)),(name,degrees)
            assigned={}
            def visit():
                if len(assigned)==4:
                    ids=tuple(sorted(assigned.values()))
                    if ids in hits:
                        return
                    pairs={cross(points[p],points[q]) for p,q in combinations(ids,2)}
                    if len(pairs)!=6:
                        return
                    actual=sum(bool(thin[p]&thin[q]) for p,q in combinations(ids,2))
                    if actual!=k or len(set().union(*(rich[p] for p in ids)))+k<8:
                        return
                    if 3 in degrees and not any(len(rich[p])==3 and any(rich[p]&rich[q] for q in ids if q!=p) for p in ids):
                        return
                    hits.add(ids)
                    return
                remaining={}
                for v in range(4):
                    if v in assigned:
                        continue
                    options=pool(degrees[v],len(graph[v]))
                    for w,u in assigned.items():
                        if w in graph[v]: options=options & neighbors(u)
                    remaining[v]=options
                v=min(remaining,key=lambda j:len(remaining[j]))
                for u in remaining[v]:
                    if u in assigned.values():continue
                    if any(w not in graph[v] and thin[t]&thin[u] for w,t in assigned.items()):continue
                    assigned[v]=u
                    visit()
                    del assigned[v]
            visit()
        print(name,"candidate four-point sets",len(hits),flush=True)
        found.update(hits)
    return points,sorted(found)


def main():
    for d in (0,1,2,3,4,5,7):
        capacity_check(d)
    points,sets=catalogue()
    print("distinct candidate placements",len(sets),flush=True)
    for d in (0,1,2,3,4,5,7):
        old=tuple(p for j,p in enumerate(OLD) if j!=d)
        viable=0
        for ids in sets:
            extra=tuple(points[j] for j in ids)
            # Test old secants first; all full arrangement tests follow only
            # when each old-determined line can retain margin at least two.
            if all(abs(BASE[i]-OLD_SIGNS[d][i]+sum(side(line,p) for p in extra))>=2
                   for i,line in enumerate(LINES) if len(ON[i])-int(d in ON[i])>=2):
                viable+=1
                if imbalance(old+extra)>=2:
                    print("WITNESS",d,extra,flush=True)
                    return
        print("deleted",d,"passed old lines",viable,"full witnesses 0",flush=True)


if __name__=="__main__":
    main()
