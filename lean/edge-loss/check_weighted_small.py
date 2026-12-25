"""All unlabelled perfectly matched trees through 14 vertices, all legal plays.

Generate arbitrary trees on the contracted matching pairs, choose independently
which endpoint each connecting edge uses, and identify isomorphic trees.
Here we work directly with occupancies. No edge words or transfer tables.
"""
from collections import Counter
from functools import cache
from itertools import permutations, product


@cache
def rooted(n):
    def forest(remain, lo):
        if remain==0:
            yield ()
        for k in range(1,remain+1):
            for t in rooted(k):
                if t<lo:
                    continue
                for rest in forest(remain-k,t):
                    yield (t,)+rest
    return tuple(forest(n-1,()))


def generate(k):
    if k==1:
        yield [{1},{0}]
        return
    for shape in rooted(k):
        # A rooted, unordered tree of contracted pairs, with root pair 0.
        edges=[]
        def visit(t,p):
            for b in t:
                c=1+len(edges)
                edges.append((p,c))
                visit(b,c)
        visit(shape,0)
        # Non-root pairs may be named so their parent attaches to endpoint 0.
        for bits in product(range(2),repeat=k-1):
            adj=[{i^1} for i in range(2*k)]
            for (p,c),b in zip(edges,bits):
                x=2*p+b
                y=2*c
                adj[x].add(y)
                adj[y].add(x)
            yield adj


def key(adj):
    def code(v,p):
        return tuple(sorted(code(w,v) for w in adj[v] if w!=p))
    return min(code(v,-1) for v in range(len(adj)))


def scores(adj):
    n=len(adj)
    full=(1<<n)-1
    def color(v,p,side):
        own=(1<<v) if side==0 else 0
        return own+sum(color(w,v,1-side) for w in adj[v] if w!=p)
    left=color(0,-1,0)
    right=full^left
    assert all((left>>i&1)!=(left>>j&1) for i in range(n) for j in adj[i])

    @cache
    def matching(a,b):
        if not a or not b:
            return 0
        d=a&-a
        v=d.bit_length()-1
        m=matching(a-d,b)
        for w in adj[v]:
            if b>>w&1:
                m=max(m,1+matching(a-d,b^(1<<w)))
        return m

    jumps=[((1<<i)|(1<<v),1<<j)
           for v,ns in enumerate(adj) for i,j in permutations(ns,2)]
    @cache
    def best(p):
        d=(left&p).bit_count()-(right&p).bit_count()
        a=d+matching(right&p,left&~p)
        b=-d+matching(left&p,right&~p)
        for take,put in jumps:
            if p&take==take and not p&put:
                x,y=best(p^take^put)
                a=max(a,x)
                b=max(b,y)
        return a,b

    fixed=[]
    a=b=-n
    for h in range(n):
        x,y=best(full^(1<<h))
        a,b=max(a,x),max(b,y)
        u,v=(x,y) if left>>h&1 else (y,x)
        score=5*u+v-3*(n//2)
        fixed.append(score)
        if n==4 and len(adj[h])==2:
            assert score==-5
        else:
            assert score>=-4
        if score==-4:
            assert n in (8,12) and max(map(len,adj))==2
            assert (u,v)==(n//4-1,n//4+1)
            def end_dist(prev,z):
                return 1+max((end_dist(z,w) for w in adj[z] if w!=prev),default=0)
            assert sorted(end_dist(h,z) for z in adj[h])==[n//2-1,n//2]
    return min(a,b),max(a,b),best.cache_info().currsize,fixed



if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    for k in range(1,8):
        seen=set()
        tight=Counter()
        states=0
        gaps=Counter()
        for adj in generate(k):
            name=key(adj)
            if name in seen:
                continue
            seen.add(name)
            a,b,n,fixed=scores(adj)
            gaps.update(fixed)
            states+=n
            assert a+b>=k
            assert 5*a+b>=3*k-2
            if a+b==k:
                assert b-a<=1
                tight[a,b]+=1
        print(k,len(seen),states,dict(tight),sum(gaps.values()),min(gaps),gaps[-4],flush=True)
