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
    todo=[full^(1<<v) for v in range(n)]
    seen=set(todo)
    a=b=-n
    for p in todo:
        d=(left&p).bit_count()-(right&p).bit_count()
        a=max(a,d+matching(right&p,left&~p))
        b=max(b,-d+matching(left&p,right&~p))
        for take,put in jumps:
            if p&take==take and not p&put:
                q=p^take^put
                if q not in seen:
                    todo.append(q)
                    seen.add(q)
    return min(a,b),max(a,b),len(seen)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    for k in range(1,8):
        seen=set()
        tight=Counter()
        states=0
        for adj in generate(k):
            name=key(adj)
            if name in seen:
                continue
            seen.add(name)
            a,b,n=scores(adj)
            states+=n
            assert a+b>=k
            assert 5*a+b>=3*k-2
            if a+b==k:
                assert b-a<=1
                tight[a,b]+=1
        print(k,len(seen),states,dict(tight),flush=True)
