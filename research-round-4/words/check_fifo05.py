"""Independently check a saved inductive FIFO closure.

The producer uses language operations on shared tries. This verifier decodes each
root, recomputes each individual transition, and derives the lookahead test
directly from the word of labels, independent of the producer's trie routines.
"""
from functools import lru_cache
import gzip
import sys


def verify(graphfile, certfile):
    with open(graphfile) as g:
        nv, ne = map(int, next(g).split())
        graph = [[] for _ in range(nv)]
        for _ in range(ne):
            u, v, label, shift = map(int, next(g).split())
            graph[u].append((v,label,shift))
    with (gzip.open(certfile,'rt') if str(certfile).endswith('.gz') else open(certfile)) as f:
        fmt, width, cvs, nd = next(f).split()
        width, cvs, nd = int(width), int(cvs), int(nd)
        if fmt!='fifo-trie-v1' or cvs!=nv or width<1 or nd<2:
            raise ValueError('bad header')
        nodes = [None,None]
        for i in range(2,nd):
            children = tuple(map(int,next(f).split()))
            if len(children)!=4 or any(x<0 or x>=i for x in children):
                raise ValueError('non-topological index')
            nodes.append(children)
        roots = [tuple(map(int,next(f).split())) for _ in graph]
        if any(len(row)!=width or any(q<0 or q>=nd for q in row) for row in roots):
            raise ValueError('bad root table')
        if f.read().strip():
            raise ValueError('trailing data')
    @lru_cache(None)
    def decode(n):
        if n==0:return frozenset()
        if n==1:return frozenset([()])
        return frozenset((c,)+t for c,sub in enumerate(nodes[n]) for t in decode(sub))
    reached = [[decode(root) for root in row] for row in roots]
    @lru_cache(None)
    def paths(v,n):
        if n==0:return ((),)
        return tuple((c,)+tuple((d+x)%4 for x in tail)
                     for target,c,d in graph[v] for tail in paths(target,n-1))
    @lru_cache(None)
    def feasible(v,q):
        for path in paths(v,2*width-1):
            pos=-1
            for i,c in enumerate(q):
                try: pos=path.index(c,pos+1)
                except ValueError: break
                if pos>width-len(q)+2*i:break
            else:return True
        return False
    def included(v,q):
        return q in reached[v][len(q)-1] or not feasible(v,q)
    def translate(q,delta):
        return tuple((x-delta)%4 for x in q)
    for edges in graph:
        for v,c,d in edges:
            if not included(v,translate((c,),d)):raise ValueError('initial state missing')
    edges_checked=states=0
    for u,row in enumerate(reached):
        for n,layer in enumerate(row,1):
            for q in layer:
                states+=1
                if len(q)!=n:raise ValueError('mixed queue lengths')
                for v,c,d in graph[u]:
                    if q[0]==c:
                        if n==1 or not included(v,translate(q[1:],d)):
                            raise ValueError('completion or uncovered pop')
                        edges_checked+=1
                    if n<width:
                        if not included(v,translate(q+(c,),d)):
                            raise ValueError('uncovered push')
                        edges_checked+=1
    print(f'verified width={width} contexts={nv} states={states} checked_moves={edges_checked}')


if __name__=='__main__':
    verify(*sys.argv[1:])
