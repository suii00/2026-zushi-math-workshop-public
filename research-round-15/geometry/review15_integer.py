"""Independent integer and one-variable sign verification for the 18-old-point obstruction."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache, reduce
from itertools import combinations
from math import gcd
from pathlib import Path
import re

# Lexicographic order after the affine normalization in the handoff.
source = Path(__file__).resolve().parents[2]/'research-round-6/geometry/OldLines15.lean'
old = [tuple(map(int, row)) for row in re.findall(r'⟨(-?\d+),(-?\d+),(\d+)⟩',source.read_text())]
# Table 3 in the article's order: (z*x/sqrt(3), z*y, z).
published=[(-3,-1,1),(36,-20,11),(3,-5,2),(1,-1,1),(1,1,2),(961,-961,520),
           (-35,-13,40),(1,5,1),(-28,-44,11),(-2,-1,1),(-1,-1,1),(0,-1,1),
           (-961,-961,520),(11,59,40),(2,-4,1),(-8,64,11),(1,7,2),(0,2,1),
           (-1,1,2),(0,961,260),(12,-23,20)]
assert sorted(((x,-y,z) for x,y,z in published),
              key=lambda p:(Q(p[0],p[2]),Q(p[1],p[2])))==old


def primitive(a):
    d=reduce(gcd,a)
    if not d: return None
    if next(v for v in reversed(a) if v)<0: d=-d
    return tuple(v//d for v in a)


def cross(a,b):
    x,y,z=a; u,v,w=b
    return primitive((y*w-z*v,z*u-x*w,x*v-y*u))


def dot(a,b):
    return sum(u*v for u,v in zip(a,b))


def sign(s):
    return (s>0)-(s<0)


eq = sorted({cross(a,b) for a,b in combinations(old,2)})
side = [[sign(dot(l,p)) for p in old] for l in eq]
rich = [i for i,row in enumerate(side) if row.count(0)>=3]


@cache
def ranks(m,imbalance,r):
    return tuple(i for i in range(m) if
                 any(3<=abs(imbalance+j-(6-r-j))<abs(i-(m-i-1)+k-(r-k))
                     for j in range(7-r) for k in range(r+1)))


def profiles(keep):
    possible=set()
    two={}
    active={}
    for i,row in enumerate(side):
        on=[v for v in keep if row[v]==0]
        if len(on)<2: continue
        score=sum(row[v] for v in keep)
        active[i]=score
        for r in range(2):
            possible.update(on[k] for k in ranks(len(on),score,r))
        if len(on)>=3: two[i]={on[k] for k in ranks(len(on),score,2)}
    hard=set(keep)-possible
    pairs={i:s&hard for i,s in two.items()}
    assert all(len(s)<=2 for s in pairs.values())
    return hard,{i:s for i,s in pairs.items() if len(s)==2},active


def covers(unused,pairs):
    if not unused:
        yield ()
        return
    v=min(unused)
    for i,s in pairs.items():
        if v in s and s<=unused:
            for rest in covers(unused-s,pairs):
                yield (i,*rest)


external = {q for i,j in combinations(rich,2)
            if (q:=cross(eq[i],eq[j]))[2] and q not in old}
degree = Counter(sum(dot(eq[i],p)==0 for i in rich) for p in external)
print('rich lines/ext. degrees',len(rich),sorted(degree.items()))
assert degree=={2:75,3:1}


@cache
def patterns(chosen):
    vertices = [(p,[j for j,l in enumerate(chosen) if not dot(p,eq[l])]) for p in external]
    vertices = [(p,js) for p,js in vertices if len(js)>=2]
    out=[]
    def dfs(i,selected,remaining):
        # Assign each of the 12 incidences exactly once, allowing at most one moving point.
        if i==len(vertices):
            if len(selected)==6 and not any(remaining): out.append((tuple(selected),None))
            if len(selected)==5 and sum(remaining)==1:
                out.append((tuple(selected),chosen[remaining.index(1)]))
            return
        p,js=vertices[i]
        dfs(i+1,selected,remaining)
        if len(selected)<6 and all(remaining[j] for j in js):
            leftover=remaining[:]
            for j in js: leftover[j]-=1
            dfs(i+1,selected+[p],leftover)
    dfs(0,[],[2]*6)
    return out


@cache
def signs(p):
    return [sign(dot(l,p)) for l in eq]


@cache
def free_signs(l):
    a,b,c=eq[l]
    x,y=(Q(-c,a),Q(0)) if a else (Q(0),Q(-c,b))
    # t -> (x+bt,y-at); on each old line the sign changes only at its affine zero.
    vals=[(u*b-v*a,u*x+v*y+w) for u,v,w in eq]
    cuts=sorted({-offset/slope for slope,offset in vals if slope})
    test=[cuts[0]-1,*cuts,*[(u+v)/2 for u,v in zip(cuts,cuts[1:])],cuts[-1]+1]
    return [[sign(s*t+d) for s,d in vals] for t in test]


hist=Counter(); counts=Counter(); shape=Counter(); survivors=[]
for deleted in combinations(range(21),3):
    hard,pairs,active=profiles([i for i in range(21) if i not in deleted])
    hist[len(hard)]+=1
    if len(hard)!=12: continue
    pool=list(covers(hard,pairs))
    counts[len(pool)]+=1
    for chosen in pool:
        for added,free in patterns(tuple(sorted(chosen))):
            shape[free is None]+=1
            scores=[(i,score+sum(signs(p)[i] for p in added)) for i,score in active.items()]
            if free is not None:
                if any(abs(s)<2 for i,s in scores): continue
                if not any(all(abs(s+row[i])>=3 for i,s in scores) for row in free_signs(free)): continue
            elif any(abs(s)<3 for i,s in scores): continue
            survivors.append((deleted,added,free))
print('hard counts',sorted(hist.items()),'number of covers',sorted(counts.items()),'shapes fixed/free',shape[True],shape[False])
assert len(survivors)==1 and survivors[0][2] is None
deleted,added,_=survivors[0]
witness=(879,1693,65)
names=[('old',i,p) for i,p in enumerate(old) if i not in deleted]+[('new',i,p) for i,p in enumerate(added)]
counts=Counter(sign(dot(witness,p)) for _,_,p in names)
online=[(t,i,p) for t,i,p in names if dot(witness,p)==0]
print('deleted',deleted,'witness positive/on/negative',counts[1],counts[0],counts[-1],'on line',online)
assert counts[1]==counts[-1] and counts[0]>=2
