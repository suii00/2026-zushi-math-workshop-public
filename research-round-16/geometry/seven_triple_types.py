"""Classify two to four three-new lines on seven points, then bound useful supports."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path

from seven_general15 import (DELETIONS, LINES, OLD, ON, RICH, bits, meet, pivot_profile,
                             population, possible)


def line_types(number):
    triples = [bits(v) for v in combinations(range(7),3)]
    relabel = [[sum(1 << perm[i] for i in range(number) if m & (1 << i))
                for m in range(1 << number)] for perm in permutations(range(number))]
    types = Counter()
    for lines in combinations(triples,number):
        if any(population(a&b)>1 for a,b in combinations(lines,2)):
            continue
        memberships = [bits(i for i,l in enumerate(lines) if l & (1 << v)) for v in range(7)]
        key = min(tuple(sorted(row[m] for m in memberships)) for row in relabel)
        types[key] += 1
    return types


def counts(key, number, hard_size):
    triples = [tuple(v for v,m in enumerate(key) if m & (1 << i)) for i in range(number)]
    pair_lines = [e for e in combinations(range(7),2) if all(not set(e)<=set(t) for t in triples)]
    result = set()
    for roles in product((1,2), repeat=number):  # All lines of this diagram are useful.
        short, rich = roles.count(1), roles.count(2)
        # At most one new point has degree three on the rich lines, the other six
        # have degree at most two. Each useful rich triple uses three incidences.
        max_pairs=min(len(pair_lines),(15-3*rich)//2)
        for k in range(max(0,(hard_size+1)//2-short-rich),max_pairs+1):
            for pairs in combinations(pair_lines,k):
                rich_lines = list(pairs)+[t for r,t in zip(roles,triples) if r==2]
                deg = [sum(v in l for l in rich_lines) for v in range(7)]
                if max(deg)>3 or deg.count(3)>1:
                    continue
                if any(max(deg[v] for v in t)>=3 or sum(deg[v]>=2 for v in t)>1
                       for r,t in zip(roles,triples) if r==1):
                    continue
                result.add((k,short,rich))
    return result


def capacity_catalog(key, number, hard_size):
    """Independently maximize pair edges with vertex capacities for each pencil choice."""
    lines=[tuple(v for v,x in enumerate(key) if x & (1<<i)) for i in range(number)]
    edges=[(a,b) for a,b in combinations(range(7),2)
           if all(a not in t or b not in t for t in lines)]
    @lru_cache(None)
    def max_edges(i,cap):
        if i==len(edges):
            return 0
        a,b=edges[i]
        best=max_edges(i+1,cap)
        if cap[a] and cap[b]:
            nxt=list(cap)
            nxt[a]-=1
            nxt[b]-=1
            best=max(best,1+max_edges(i+1,tuple(nxt)))
        return best
    result=set()
    for roles in product((1,2),repeat=number):
        short=[t for t,r in zip(lines,roles) if r==1]
        rich=[t for t,r in zip(lines,roles) if r==2]
        best=-1
        for origin in (None,*range(7)):
            for exceptional in product(*short):
                cap=[2+(v==origin) for v in range(7)]
                for t,s in zip(short,exceptional):
                    for v in t:
                        cap[v]=min(cap[v],1+(s==v))
                for t in rich:
                    for v in t:
                        cap[v]-=1
                if min(cap)>=0:
                    best=max(best,max_edges(0,tuple(cap)))
        result.update((k,len(short),len(rich))
                      for k in range(max(0,(hard_size+1)//2-number),best+1))
    return result


def export(path, size, patterns, coordinates):
    points = {}
    xs = [[-1]*len(LINES) for _ in LINES]
    through = {}
    for i,j in combinations(range(len(LINES)),2):
        hit = meet(LINES[i], LINES[j])
        if hit is not None:
            xs[i][j] = xs[j][i] = points.setdefault(hit,len(points))
            through.setdefault(hit,set()).update((i,j))
    assert Counter(map(len,through.values()))=={2:8811,3:97,4:3}
    rich=set(RICH)
    assert Counter(map(len,ON))=={2:135,3:15,5:3}
    multi={p:row for p,row in through.items() if len(row & rich)>=2}
    assert [p for p,row in multi.items() if len(row & rich)>=3]==[(0,0,1)]
    assert all(sum(i in row for row in multi.values())<=1 for i in range(len(LINES)) if i not in rich)
    assert through[0,0,1]<=rich
    # Lexicographic order is a linear order on every affine support.
    from fractions import Fraction
    normalized=[(Fraction(x,z),Fraction(y,z)) for x,y,z in OLD]
    assert normalized==sorted(normalized)
    if coordinates:
        with open(coordinates,'w') as f:
            print(len(OLD),len(LINES),len(points),file=f)
            for p in (*OLD,*LINES,*points):
                print(*p,file=f)
    records = []
    for deleted in DELETIONS:
        hard,pairs,active = pivot_profile(deleted)
        if population(hard)!=size:
            continue
        supports = []
        for i,score in active:
            on = [p for p in ON[i] if p not in deleted]
            three = hard & bits(on[j] for j in possible(len(on),score,3))
            assert population(three)<=2
            if three or i in pairs:
                supports.append((i,pairs.get(i,0),three,int(i in RICH)))
        records.append((deleted,hard,supports))
    with open(path,'w') as f:
        print(len(LINES),len(points),len(patterns),len(records),file=f)
        for row in xs:
            print(*row,file=f)
        for p in patterns:
            print(*p,file=f)
        for dead,hard,ss in records:
            print(*dead,hard,len(ss),file=f)
            for row in ss:
                print(*row,file=f)


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('hard',type=int,choices=(11,13,15,17))
    parser.add_argument('--triples',type=int,nargs='+',choices=(2,3,4),default=(2,3,4))
    parser.add_argument('--export',type=Path)
    parser.add_argument('--coordinates',type=Path)
    args=parser.parse_args()
    all_patterns=set()
    for number in args.triples:
        types=line_types(number)
        expected={2:[70,315],3:[105,630,840],4:[210,840,1260]}
        assert sorted(types.values())==expected[number]
        for key,n in sorted(types.items()):
            values=counts(key,number,args.hard)
            assert values==capacity_catalog(key,number,args.hard)
            all_patterns.update(values)
            print(number,key,n,sorted(values))
    if args.export:
        export(args.export,args.hard,sorted(all_patterns),args.coordinates)
