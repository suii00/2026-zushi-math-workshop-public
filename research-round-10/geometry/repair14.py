"""Repair the three failed alignments by changing incident comparisons in the disks."""
from itertools import combinations, product
from pathlib import Path
import sys
from heapq import heapify,heappop,heappush

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"research-round-9/geometry"))
from reorient14 import local_orders, accepts, edge, good, girth

def variants(order):
    pairs = [(i,j) for i,j in combinations(range(len(order)),2) if set(order[i]) & set(order[j])]
    yield (),order
    for swap in pairs:
        after=[[] for _ in order]
        incoming=[0 for _ in order]
        for i,j in pairs:
            if (i,j)==swap:
                i,j=j,i
            after[i].append(j)
            incoming[j]+=1
        ready=[i for i,n in enumerate(incoming) if n==0]
        heapify(ready)
        result=[]
        while ready:
            i=heappop(ready)
            result.append(order[i])
            for j in after[i]:
                incoming[j]-=1
                if not incoming[j]:
                    heappush(ready,j)
        if len(result)==len(order) and accepts(result,1+max(max(e) for e in order)):
            yield tuple(order[i] for i in swap),result

def merge(left,right,n,m,a,b,h):
    seam=[(a+i)%5 for i in range(3)]
    labels=dict(zip(((b+h*i)%5 for i in range(3)),seam))
    for v in range(m):
        if v not in labels:
            labels[v]=n+len(labels)-3
    right=[edge(labels[u],labels[v]) for u,v in right]
    common=set(left)&set(right)
    assert common=={edge(seam[i],seam[i+1]) for i in (0,1)}
    anchors=[e for e in left if e in common]
    if [e for e in right if e in common]!=anchors:
        right=right[::-1]
    blocks=[]
    for order in (left,right):
        row=[[]]
        for e in order:
            if e in common: row.append([])
            else: row[-1].append(e)
        blocks.append(row)
    for flags in product(range(2),repeat=3):
        seq=[]
        for i,f in enumerate(flags):
            seq.extend(blocks[f][i]+blocks[1-f][i]+anchors[i:i+1])
        if accepts(seq,n+m-3):
            adj=[[] for _ in range(n+m-3)]
            for j,(u,v) in enumerate(seq):
                adj[u].append((v,j))
                adj[v].append((u,j))
            assert len(seq)==len(set(seq))==len(set(left)|set(right))
            assert girth(adj)==5 and good(adj,list(range(len(seq))))
            return flags,seq

def repair(location,ls,rs,n,m):
    for f1,o1 in ls:
        for f2,o2 in rs:
            if bool(f1)+bool(f2)>1: continue
            win=merge(o1,o2,n,m,*location)
            if win:
                print("alignment",location,"left flip",f1,"right flip",f2,"block choices",win[0])
                print("rank certificate (vertex labels after identification)",' '.join(f'{u}-{v}' for u,v in win[1]))
                return True
    return False

if __name__=="__main__":
    left,right,n,m=local_orders()
    ls=list(variants(left))
    rs=list(variants(right))
    for location in [(3,3,1),(4,2,1),(4,4,-1)]:
        assert repair(location,ls,rs,n,m), location
