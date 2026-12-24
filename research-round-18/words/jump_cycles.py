"""Search direct fixed local types for powers of the substitution, over all directions together."""
import json
import argparse
from array import array
from functools import lru_cache
from math import gcd
from pathlib import Path

S=("0012","112","022")
def subst(w): return "".join(S[int(c)] for c in w)
def word(g):
    w="0"
    for _ in range(g): w=subst(w)
    return w
def pref(w,c):
    t=array('i',[0]);n=0
    for x in w:n+=x==c;t.append(n)
    return t
def diffs(a,b,c,d):return (c-2*b+a,d-2*c+b)
def vec(A,B,s,h):
    return diffs(A[s],A[s+h],A[s+2*h],A[s+3*h])+diffs(B[s],B[s+h],B[s+2*h],B[s+3*h])
def direction(v):
    x,y,z,t=v
    if x*t!=y*z:return None
    if x==z==0:x,z=y,t
    if x==z==0:return None
    g=gcd(x,z);d,e=z//g,-x//g
    if d<0 or (d==0 and e<0):d,e=-d,-e
    if max(0,d,e)-min(0,d,e)>8:return None
    return d,e
def scan(g,k,maxh,ks,done,out):
    w=word(g)
    op=[str(j) for j in range(3)]
    for _ in range(k):op=[subst(x) for x in op]
    big="".join(op[int(x)] for x in w)
    lens=[len(x) for x in op];z=[0]
    for c in w:z.append(z[-1]+lens[int(c)])
    A,B=pref(w,"0"),pref(w,"1");C,D=pref(big,"0"),pref(big,"1")
    roots=[]
    for h in range(3,maxh+1):
        for s in range(1,len(w)-3*h):
            v=vec(A,B,s,h); de=direction(v)
            if de is not None and de not in done:roots.append((de,s,h,v))
    # Interior matching is done separately at four endpoints.
    for K in ks:
        R=(3**k-1)*K
        @lru_cache(None)
        def hits(i):
            pat=w[i-K:i+K];start=z[i]-R-K;stop=z[i]+R+K
            j=big.find(pat,start,stop);vals=[]
            while j>=0:
                vals.append(j+K);j=big.find(pat,j+1,stop)
            return vals
        for de,s,h,v in roots:
            if de in done or h<=2*K or s<K or s+3*h+K>len(w):continue
            loc=[s+i*h for i in range(4)]
            h0,h1,h2,h3=map(hits,loc);v2,v3=set(h2),set(h3)
            if not v2 or not v3:continue
            solution=None
            for u in h0:
                if solution:break
                for a in h1:
                    hnew=a-u
                    if 2*a-u in v2 and 3*a-2*u in v3 and vec(C,D,u,hnew)==v:
                        solution=(u,hnew);break
            if solution:
                u,hnew=solution
                offsets=[u+i*hnew-z[j] for i,j in enumerate(loc)]
                r=max(map(abs,offsets)); assert r<=R and hnew>h
                row=dict(d=de[0],e=de[1],radius=r,g=g,k=k,s=s,h=h,access=[],cycle=[offsets])
                with out.open("a") as f: print(json.dumps(row,separators=(",",":")),file=f)
                done.add(de)
        hits.cache_clear()
        print("g",g,"power",k,"context",K,"covered",len(done),flush=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("base",type=Path);ap.add_argument("out",type=Path)
    args=ap.parse_args()
    done=set()
    for p in (args.base,args.out):
        if p.exists():
            for line in p.read_text().splitlines():
                r=json.loads(line); done.add((r["d"],r["e"]))
    for k,g,h in [(2,6,82),(3,6,92),(4,6,100),(2,7,180),(3,7,160),(4,7,160),(5,7,160),(3,8,280)]:
        scan(g,k,h,(1,2,3,5,8,12,18,28),done,args.out)
        if len(done)==66:break
