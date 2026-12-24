#!/usr/bin/env python3
"""Independent, deterministic checks for the 10-vertex graph in proof.md.

No SAT/SMT solver and no graph package is used. It checks the original
nondecreasing-path definition as well as the local-minimum cycle criterion.
"""
from collections import Counter, defaultdict
from itertools import combinations

L = {
    (0,5):13, (0,6):4, (0,9):5,
    (1,5):2, (1,7):9, (1,9):6,
    (2,6):7, (2,7):1, (2,8):12,
    (3,6):14, (3,8):11, (3,9):3,
    (4,7):8, (4,8):0, (4,9):15,
    (5,8):10,
}
M = {e for e,x in L.items() if x < 5}
V = sorted({v for e in L for v in e})
A = {v:set() for v in V}
for u,v in L:
    A[u].add(v); A[v].add(u)

def canonical_cycle(c):
    variants=[]
    for d in (c,list(reversed(c))):
        for i in range(len(d)):
            q=d[i:]+d[:i]
            variants.append(tuple(q))
    return min(variants)

def simple_cycles():
    found=set()
    def dfs(start,current,path,seen):
        for nxt in A[current]:
            if nxt == start and len(path)>=3:
                found.add(canonical_cycle(path))
            elif nxt > start and nxt not in seen:
                dfs(start,nxt,path+[nxt],seen|{nxt})
    for start in V:
        dfs(start,start,[start],{start})
    return sorted(found)

def edge_labels(c):
    return [L[tuple(sorted((c[i],c[(i+1)%len(c)])))] for i in range(len(c))]

def minima(c):
    x=edge_labels(c)
    return [i for i,a in enumerate(x) if a<x[i-1] and a<x[(i+1)%len(x)]]

def nondecreasing_paths():
    paths=[]
    def dfs(start,current,path,last,seen):
        if len(path)>1:
            paths.append(tuple(path))
        for nxt in A[current]:
            if nxt in seen:
                continue
            value=L[tuple(sorted((current,nxt)))]
            if value>=last:
                dfs(start,nxt,path+[nxt],value,seen|{nxt})
    for start in V:
        for nxt in A[start]:
            value=L[tuple(sorted((start,nxt)))]
            dfs(start,nxt,[start,nxt],value,{start,nxt})
    return paths

def main():
    assert V == list(range(10))
    assert len(L) == 16
    b10=sum(bin(i).count("1") for i in range(10))
    assert b10 == 15
    cycles=simple_cycles()
    assert len(cycles) == 85
    length_counts=Counter(map(len,cycles))
    assert length_counts == Counter({4:6,5:8,6:16,7:12,8:19,9:18,10:6})
    assert all(len(minima(c))>=2 for c in cycles)
    low_counts=Counter()
    for c in cycles:
        es={tuple(sorted((c[i],c[(i+1)%len(c)]))) for i in range(len(c))}
        low_counts[len(es&M)] += 1
    assert sum(v for k,v in low_counts.items() if k<=1) == 14
    paths=nondecreasing_paths()
    endpoints=Counter((p[0],p[-1]) for p in paths)
    assert paths and max(endpoints.values()) == 1
    # Also check the structural reduction used in the hand proof:
    # G-M consists only of QL, QR and the connecting path 9-0-5-8.
    expected={9:{0,1,4},0:{9,5},5:{0,8},8:{5,2,3},
              1:{9,7},7:{1,4},4:{7,9},
              2:{8,6},6:{2,3},3:{6,8}}
    actual={v:{w for w in A[v] if tuple(sorted((v,w))) not in M} for v in V}
    assert actual == expected
    print('vertices:',len(V),'edges:',len(L),'b(10):',b10)
    print('simple cycles:',len(cycles),'lengths:',dict(sorted(length_counts.items())))
    print('cycles by number of low matching edges:',dict(sorted(low_counts.items())))
    print('cycles needing the 14-row hand check:',sum(v for k,v in low_counts.items() if k<=1))
    print('nondecreasing simple paths:',len(paths),'maximum number with a fixed ordered endpoint pair:',max(endpoints.values()))
    print('PASS: f(10) >= 16 > 15 = b(10), and the graph satisfies the original good-labeling definition.')
if __name__=='__main__':
    main()
