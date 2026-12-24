"""Replay cycle certificates on exact substituted words by random-access prefix counts."""
import json
from functools import lru_cache
from pathlib import Path
from math import gcd
import sys
sigma=("0012","112","022")
@lru_cache(None)
def block(g,c):
    if g==0:return tuple(int(c==str(i)) for i in range(3))
    return tuple(sum(block(g-1,x)[i] for x in sigma[int(c)]) for i in range(3))

@lru_cache(maxsize=100000)
def pref(g,c,i):
    assert 0<=i<=sum(block(g,c))
    if not i:return (0,0,0)
    if i==sum(block(g,c)):return block(g,c)
    result=[0,0,0]
    for ch in sigma[int(c)]:
        counts=block(g-1,ch); n=sum(counts)
        if i<=n:
            extra=pref(g-1,ch,i)
            return tuple(a+b for a,b in zip(result,extra))
        for j in range(3):result[j]+=counts[j]
        i-=n
    raise AssertionError("prefix")

def state(g,points,k,r,power,d,e):
    assert points[0]>=k and points[-1]+k<=sum(block(g,"0"))
    lengths=[b-a for a,b in zip(points,points[1:])]
    assert len(set(lengths))==1 and (3**power-1)*lengths[0]>2*r
    ps=[pref(g,"0",i) for i in points]
    blocks=[tuple(y-x for x,y in zip(a,b)) for a,b in zip(ps,ps[1:])]
    assert len({d*v[0]+e*v[1] for v in blocks})==1
    differences=tuple(tuple(y-x for x,y in zip(a,b)) for a,b in zip(blocks,blocks[1:]))
    contexts=[]
    for j in points:
        samples=[pref(g,"0",t) for t in range(j-k,j+k+1)]
        contexts.append(''.join(str(next(i for i in range(3) if b[i]>a[i]))
                                for a,b in zip(samples,samples[1:])))
    return differences,tuple(contexts)

def verify(row):
    d,e,r,g,s,h=(row[k] for k in ("d","e","radius","g","s","h"))
    assert gcd(d,e)==1 and max(0,d,e)-min(0,d,e)<=8 and row["cycle"]
    power=row.get("k",1)
    k=max(1,(r+3**power-2)//(3**power-1))
    image_lengths=[sum(block(power,str(i))) for i in range(3)]
    pts=[s+j*h for j in range(4)]
    def step(ds):
        nonlocal pts,g
        assert len(ds)==4 and max(map(abs,ds))<=r
        old=pts[1]-pts[0]
        pts=[sum(a*b for a,b in zip(image_lengths,pref(g,"0",x)))+u for x,u in zip(pts,ds)]
        g+=power
        assert pts[1]-pts[0]>old
        return state(g,pts,k,r,power,d,e)
    control=state(g,pts,k,r,power,d,e)
    for offsets in row["access"]:control=step(offsets)
    for _ in range(3):
        for offsets in row["cycle"]:final=step(offsets)
        assert final==control
    return pts[1]-pts[0]

p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("projections.jsonl")
rows=[json.loads(s) for s in p.read_text().splitlines()]
assert len({(r["d"],r["e"]) for r in rows})==len(rows)
for r in sorted(rows,key=lambda x:(x["d"],x["e"])):
    h=verify(r)
    print(r["d"],r["e"],"power",r.get("k",1),"R",r["radius"],"access",len(r["access"]),"cycle",len(r["cycle"]),"period after three cycles",h)
print("verified distinct pumpable directions",len(rows))

directions={(r["d"],r["e"]) for r in rows}
def direction(x,y,z):
    d,e=x-z,y-z
    k=gcd(d,e)
    if not k:return None
    sign=1 if (d,e)>(0,0) else -1
    return d//k*sign,e//k*sign
from itertools import product
profiles=[direction(*w) for w in product(range(9),repeat=3)]
print("primitive directions",len(set(profiles)-{None}),"missing",sorted(set(profiles)-directions-{None}))
print("length-8 weight triples ruled out (including constants)",sum(t is None or t in directions for t in profiles),"of",len(profiles))

for length in range(1,9):
    available={direction(*w) for w in product(range(length+1),repeat=3)}-{None}
    print("uniform code length",length,"certified primitive directions",len(available & directions),"of",len(available))
