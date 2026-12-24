"""Restrict the 49-vertex certificate to two disks, and re-merge the ranks by block."""
from itertools import product
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-6/geometry'))
from patch14 import edge, good, joined, patch


def data():
    edges,adj=joined()
    master=list(map(int,(ROOT/'research-round-6/geometry/rank14.txt').read_text().split()))
    part,n=patch(False)
    other,m=patch(True)
    lift=lambda i:i if i<3 else i+n-3
    sets=[part, {edge(lift(i),lift(j)) for i,j in other}]
    sets=[{edges.index(e) for e in es} for es in sets]
    shared=sets[0]&sets[1]
    seq=[[x for x in master if x in s] for s in sets]
    blocks=[]
    for ls in seq:
        row=[[]]
        for e in ls:
            if e in shared: row.append([])
            else: row[-1].append(e)
        blocks.append(row)
    return edges,adj,[e for e in master if e in shared],blocks,master


def repeat_endpoint(adj,order):
    """Process edges in increasing order; each arrival extends all earlier walks."""
    n=len(adj)
    ends=[None]*len(order)
    for u,row in enumerate(adj):
        for v,e in row:
            if u<v: ends[e]=(u,v)
    for s in range(n):
        visited=1<<s
        for e in order:
            u,v=ends[e]
            if (visited>>u&1) and (visited>>v&1): return s,u,v
            if (visited>>u&1) or (visited>>v&1): visited |= (1<<u)|(1<<v)
    return None


def merge_blocks(blocks, anchors, patterns):
    ranks=[]
    for k,pattern in enumerate(patterns):
        cursor=[0,0]
        for p in pattern:
            ranks.append(blocks[p][k][cursor[p]])
            cursor[p]+=1
        assert cursor==[len(row[k]) for row in blocks]
        if k<len(anchors): ranks.append(anchors[k])
    return ranks


if __name__=='__main__':
    edges,adj,anchors,blocks,base=data()
    print('anchors', [edges[i] for i in anchors], 'block lengths', [[len(x) for x in row] for row in blocks])
    for bits in product(range(2),repeat=3):
        patterns=[[p for p in (b,1-b) for _ in blocks[p][k]] for k,b in enumerate(bits)]
        order=merge_blocks(blocks,anchors,patterns)
        witness=repeat_endpoint(adj,order)
        assert good(adj,[order.index(i) for i in range(len(edges))]) == (witness is None)
        print(bits,'good' if witness is None else witness)
