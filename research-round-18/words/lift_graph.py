"""Exact finite graph of bounded four-cut lifts of projected Dekking cubes."""
from collections import deque
from functools import lru_cache
from itertools import accumulate, product
from math import gcd
from pathlib import Path
import argparse
import json

IMAGES=("0012","112","022")
def expand(w): return "".join(IMAGES[int(x)] for x in w)
def vec(w): return tuple(w.count(c) for c in "012")
def diff(a,b): return tuple(x-y for x,y in zip(a,b))
def scale(v,a): return tuple(x*a for x in v)
def matrix(v):
    a,b,c=v
    return (2*a+c,a+2*b,a+b+2*c)
def weight(v,d,e):return d*v[0]+e*v[1]
def cut_state(w,s,h,K):
    cuts=[s+j*h for j in range(4)]
    blocks=[vec(w[i:i+h]) for i in cuts[:3]]
    return (tuple(w[i-K:i+K] for i in cuts),diff(blocks[1],blocks[0]),diff(blocks[2],blocks[1]))

def graph(d,e,R,g,hmax):
    assert gcd(d,e)==1 and R>=1
    K=(R+1)//2
    bound=4*R*max(abs(d),abs(e))
    q=d*d-d*e+e*e
    v=(e,-d,d-e)
    def live(D):
        a=next(D[i]//v[i] for i in range(3) if v[i])
        assert scale(v,a)==D
        return abs(a)*q<=bound
    @lru_cache(None)
    def local(ctx,t):
        left=expand(ctx[:K]); image=left+expand(ctx[K:]); i=len(left); j=i+t
        assert K<=j<=len(image)-K
        return image[j-K:j+K],scale(vec(image[min(i,j):max(i,j)]),1 if t>=0 else -1)
    def moves(key):
        ctx,V,W=key
        V=matrix(V);W=matrix(W)
        for a,b in product(range(-R,R+1),repeat=2):
            c=2*b-a-sum(V);f=2*c-b-sum(W)
            if max(abs(c),abs(f))>R:continue
            offsets=(a,b,c,f)
            children,corrections=zip(*(local(x,t) for x,t in zip(ctx,offsets)))
            delta=[diff(corrections[i+1],corrections[i]) for i in range(3)]
            X=tuple(x+u-v for x,u,v in zip(V,delta[1],delta[0]))
            Y=tuple(x+u-v for x,u,v in zip(W,delta[2],delta[1]))
            if weight(X,d,e) or weight(Y,d,e):continue
            assert sum(X)==sum(Y)==0
            if live(X) and live(Y):yield (children,X,Y),offsets
    w="0"
    for _ in range(g):w=expand(w)
    totals=[0,*accumulate(d if c=="0" else e if c=="1" else 0 for c in w)]
    origins={}
    for h in range(R+1,hmax+1):
        for s in range(K,len(w)-3*h-K+1):
            p=[totals[s+j*h] for j in range(4)]
            if p[1]-p[0]!=p[2]-p[1] or p[2]-p[1]!=p[3]-p[2]:continue
            state=cut_state(w,s,h,K)
            if live(state[1]) and live(state[2]):origins.setdefault(state,(s,h))
    # A DFS back edge gives a pumpable cycle. Previously finished vertices
    # have no cycle reachable from them when no solution has yet been found.
    finished=set(); active={}; path=[]; actions=[]
    def walk(node):
        if node in active:return active[node],list(actions)
        if node in finished:return None
        active[node]=len(path);path.append(node)
        for child,t in moves(node):
            actions.append(t); ans=walk(child)
            if ans is not None:return ans
            actions.pop()
        path.pop();active.pop(node);finished.add(node)
        return None
    for node,(s,h) in origins.items():
        sol=walk(node)
        if sol is not None:
            cut,edges=sol
            return dict(d=d,e=e,radius=R,g=g,s=s,h=h,access=edges[:cut],cycle=edges[cut:],origin_states=len(origins))
    return dict(d=d,e=e,radius=R,g=g,hmax=hmax,origin_states=len(origins),reachable=len(finished))

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--radius",type=int,default=1); ap.add_argument("--generation",type=int,default=5)
    ap.add_argument("--max-period",type=int,default=35); ap.add_argument("--cap",type=int,default=3)
    args=ap.parse_args()
    candidates=[(d,e) for d in range(args.cap+1) for e in range(-args.cap,args.cap+1)
                if gcd(d,e)==1 and (d or e>0)]
    for d,e in candidates:
        print(json.dumps(graph(d,e,args.radius,args.generation,args.max_period),separators=(",",":")),flush=True)
