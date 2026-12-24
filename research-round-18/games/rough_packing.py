"""Build edge-disjoint sample P3 circles; retain only the mandatory odd edge."""
from random import Random
from functools import cache
from math import isqrt
rng=Random(20261214)

@cache
def factors(z):
    out=[]
    for p in range(2,isqrt(z)+1):
        while z%p==0:
            out.append(p);z//=p
    if z>1: out.append(z)
    return out

def build(n,c,s,goal):
    base=[set() for i in range(n+1)]
    required=(1,3) if n%2 and c==1 else None
    def edge(i,j):
        f=factors(c*i*j+s)
        return (1<=len(f)<=3 and len(set(f))==len(f) and min(f)**4>n) or tuple(sorted((i,j)))==required
    for i in range(1,n+1):
        for j in range(i+1,n+1):
            if edge(i,j):base[i].add(j);base[j].add(i)
    seen=set()
    for trial in range(goal):
        for attempt in range(96):
            path=[1,3] if required else [1]
            remaining=set(range(1,n+1))-set(path)
            budget=1000
            def walk():
                nonlocal budget
                if not remaining:return path[0] in base[path[-1]]
                if budget<=0:return False
                budget-=1
                opts=list(base[path[-1]]&remaining);rng.shuffle(opts)
                opts.sort(key=lambda x:len(base[x]&remaining))
                for x in opts:
                    remaining.remove(x);path.append(x)
                    if walk():return True
                    path.pop();remaining.add(x)
                return False
            if walk(): break
        else: break
        assert sorted(path)==list(range(1,n+1))
        for a,b in zip(path,path[1:]+path[:1]):
            an,bn=sorted((a,b))
            assert edge(an,bn)
            if (an,bn)==required:continue
            assert (an,bn) not in seen
            seen.add((an,bn));base[a].remove(b);base[b].remove(a)
    else:trial=goal
    print('n',n,'F coefficients',c,s,'packing',trial,'distinct non-exception edges',len(seen))
    assert len(seen)==trial*(n-bool(required))
for n in (40,41,80,81):
    for c,s in ((1,-1),(2,-1),(2,1)):build(n,c,s,6)
