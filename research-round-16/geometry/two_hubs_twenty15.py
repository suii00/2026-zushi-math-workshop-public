"""Exclude two arbitrary new points after two rich-line intersections have been fixed."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

from audit_low_usefulness import OLD
from collinear_insert15 import imbalance
from four_triples import cross, dot, sign
from twenty_hubs15 import catalogue


@lru_cache(maxsize=131072)
def location(point):
    x,y,z = point
    return Fraction(x,z), Fraction(y,z)


@lru_cache(maxsize=524288)
def intersection(a,b):
    return cross(a,b)


def possible_difference(score,new):
    off = 2-new
    return min((abs(score+2*i-off) for i in range(off+1)
                if abs(score+2*i-off)>=2),default=25)


def prepared_base(points):
    old = points[:20]
    members = defaultdict(set)
    for i,j in combinations(range(20),2):
        members[intersection(old[i],old[j])].update((i,j))
    return {line:(tuple(ids),sum(sign(dot(line,p)) for p in old))
            for line,ids in members.items()}


def add_two(old_lines,points):
    lines = {}
    extras = points[20:]
    for line,(ids,score) in old_lines.items():
        u,v = [sign(dot(line,p)) for p in extras]
        lines[line] = ((*ids,*([20] if not u else []),*([21] if not v else [])),score+u+v)
    extra_lines = {intersection(p,q) for p in extras for q in points if p!=q}
    for line in extra_lines-lines.keys():
        signs = [sign(dot(line,p)) for p in points]
        lines[line] = (tuple(i for i,s in enumerate(signs) if not s),sum(signs))
    return lines


def mask(ids):
    return sum(1<<i for i in ids)


def fixed_incidence(order, rank, hard, delta):
    s = len(order)
    old = mask(p for j,p in enumerate(order) if hard & (1<<p)
               and abs(2*(j+(j>=rank))-s)>delta)
    return old, abs(2*rank-s)>delta


def templates(base, old_lines):
    lines = add_two(old_lines,base)
    rich = {line:(tuple(sorted(ids,key=lambda i:location(base[i]))),d)
            for line,(ids,d) in lines.items() if len(ids)>=3}
    hard = (1<<22)-1
    for ids,d in rich.values():
        floor = possible_difference(d,0)
        hard &= ~mask(p for j,p in enumerate(ids) if abs(2*j+1-len(ids))>floor)
    positions = {}
    max_mask = {}
    for line,(order,d) in rich.items():
        table = [fixed_incidence(order,t,hard,possible_difference(d,1))
                 for t in range(len(order)+1)]
        positions[line] = table
        cap = 0
        for m,_ in table:
            cap |= m
        max_mask[line] = cap
    fixed_base = set(base)
    ranks = {}
    def role(line,point):
        key = line,point
        if key not in ranks:
            rank = sum(location(base[i])<location(point) for i in rich[line][0])
            ranks[key] = positions[line][rank]
        return ranks[key]

    # The two new points are on different old secants. Their witnesses must
    # contain at least three fixed points unless they share an old secant.
    hubs = defaultdict(set)
    for l,m in combinations(rich,2):
        p = intersection(l,m)
        if p[2] and p not in fixed_base:
            hubs[p].update((l,m))
    options = []
    for line,table in positions.items():
        served = [m for m,fresh in table if fresh]
        cap = 0
        for m in served:
            cap |= m
        if served:
            options.append((cap,None,line))
    for p,through in hubs.items():
        cap = 0
        fresh = False
        for line in through:
            m,eligible = role(line,p)
            cap |= m
            fresh |= eligible
        if fresh:
            options.append((cap,p,None))
    for (m,p,l),(n,q,k) in combinations(options,2):
        if hard & ~(m|n):
            continue
        if p and q and cross(p,q) in lines:
            continue
        if (p and k and not dot(k,p)) or (q and l and not dot(l,q)):
            continue
        yield "separate",p,q,l,k

    # On a shared old secant only that one line may contain both additions.
    for axis,(ids,d) in lines.items():
        if abs(d)<2:
            continue
        if len(ids)>=3:
            order = rich[axis][0]
        else:
            order = ids  # both ranks give the same absolute bound
        todo = hard & ~mask(p for j,p in enumerate(order)
                            if abs(2*j+1-len(order))+2>abs(d))
        if not todo:
            yield "shared",None,None,axis,axis
            continue
        hits = defaultdict(int)
        for line in rich:
            if line==axis or not (max_mask[line]&todo):
                continue
            p = intersection(axis,line)
            if p[2] and p not in fixed_base:
                hits[p] |= role(line,p)[0] & todo
        partial = []
        for p,m in hits.items():
            if m==todo:
                yield "shared",p,None,None,axis
            elif m:
                partial.append((p,m))
        for (p,m),(q,n) in combinations(partial,2):
            if todo==(m|n):
                yield "shared",p,q,None,None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deleted",nargs="+",type=int,default=[0,1,2,3,4,5,7])
    args = parser.parse_args()
    hubs = catalogue()[21:]
    for d in args.deleted:
        old = tuple(p for i,p in enumerate(OLD) if i!=d)
        fixed = prepared_base(old)
        counts = Counter()
        for a,b in combinations(hubs,2):
            base = old+(a,b)
            for kind,p,q,l,k in templates(base,fixed):
                assert p and q and not l and not k,(d,a,b,kind,p,q,l,k)
                result = imbalance(base+(p,q))
                assert result==0
                counts[kind,result]+=1
        print("deleted",d,"base sets",len(hubs)*(len(hubs)-1)//2,
              "possible placements and actual minima", sorted(counts.items()),flush=True)


if __name__=="__main__":
    main()
