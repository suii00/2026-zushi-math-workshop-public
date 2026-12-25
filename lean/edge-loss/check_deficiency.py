"""Check both orientations of the matching bound from arbitrary occupied sets."""
from collections import Counter
from functools import cache
from itertools import permutations
from random import Random

def verify(adj, left, counts):
    n=len(adj)
    full=(1<<n)-1
    M=(1<<left)-1
    C=full^M
    moves=[((1<<a)|(1<<b),1<<c) for b,row in enumerate(adj) for a,c in permutations(row,2)]

    @cache
    def match(a,b):
        if not a or not b:
            return 0
        u=a&-a
        best=match(a^u,b)
        for j in adj[u.bit_length()-1]:
            if (b>>j)&1:
                best=max(best,1+match(a^u,b^(1<<j)))
        return best

    @cache
    def scores(p):
        def side(X,Y):
            ordinary=(p&X).bit_count()-(p&Y).bit_count()+match(Y&p,X&~p)
            gain=(p&Y).bit_count()-match(Y&p,X)
            return ordinary+gain,gain
        return side(M,C),side(C,M)

    # Every legal move loses one peg, so its successor is already available
    # if we visit occupancies by increasing number of pegs.
    final={}
    for p in sorted(range(full),key=int.bit_count):
        children=[p^take^put for take,put in moves if p&take==take and not p&put]
        final[p]=max((final[q] for q in children),default=p.bit_count())
        for i,(lower,gain) in enumerate(scores(p)):
            counts['sides']+=1
            assert final[p]>=lower
            if gain>0:counts['improved']+=1
            if gain>0 and lower==final[p]:counts['improved tight']+=1
            if children and max(scores(q)[i][0] for q in children)<lower:
                counts['all moves lower']+=1
    counts['graphs']+=1
    match.cache_clear()
    scores.cache_clear()

def connected(adj):
    todo=[0]
    for v in todo:
        todo.extend(adj[v]-set(todo))
    return len(todo)==len(adj)

def graph(a,b,mask):
    adj=[set() for _ in range(a+b)]
    for u in range(a):
        for v in range(a,a+b):
            if mask&1:
                adj[u].add(v)
                adj[v].add(u)
            mask>>=1
    return adj

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    counts=Counter()
    for n in range(2,8):
        for a in range(1,n//2+1):
            b=n-a
            for mask in range(1<<(a*b)):
                if mask.bit_count()>=n-1:
                    adj=graph(a,b,mask)
                    if connected(adj):verify(adj,a,counts)
    print('all <= 7',dict(counts),flush=True)
    rng=Random(20261225)
    counts=Counter()
    for n in range(8,12):
        done=0
        while done<40:
            a=rng.randint(2,n//2)
            adj=graph(a,n-a,rng.getrandbits(a*(n-a)))
            if connected(adj):
                verify(adj,a,counts)
                done+=1
    print('sample 8..11',dict(counts),flush=True)
