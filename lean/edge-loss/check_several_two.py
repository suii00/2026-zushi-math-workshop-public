"""Finite checks for Several2.md, Python 3.12.

Small cores check the forcing and reconstruction independently of the
large-graph clearance hypothesis.  The number of forced vertices is
reduced to three for the independence checks alone.
"""
from itertools import combinations, permutations
from random import Random


def fib(k):
    a,b=0,1
    for _ in range(k):
        a,b=b,a+b
    return a


def independent(n,edges):
    adj=[0]*n
    for u,v in edges:
        adj[u]|=1<<v
        adj[v]|=1<<u
    for mask in range(1<<n):
        if all(not (mask>>u&1 and mask&adj[u]) for u in range(n)):
            yield frozenset(i for i in range(n) if mask>>i&1)


def split_capacity(m,cut,occupied):
    # y_0,...,y_{m-1}. cut=0 removes the edge out of t_i.
    sizes=[]
    for mask in range(1<<m):
        if m and occupied and cut<m and mask>>(m-1)&1:
            continue
        if any(cut!=i+1 and mask>>i&3==3 for i in range(m-1)):
            continue
        sizes.append(mask.bit_count())
    return max(sizes)


def forcing():
    rng=Random(20261225)
    starts=splits=ties=0
    tables={(m,h,o):split_capacity(m,h,o)
            for m in range(9) for h in range(m+1) for o in (0,1)}
    for edges0 in ([],list(combinations(range(6),2)),
                   [(0,1),(2,3),(4,5)],
                   [(i,(i+1)%6) for i in range(6)],
                   [e for e in combinations(range(6),2) if rng.randrange(2)]):
        # Plain vertices 6,7 and the three vertices of P are universal.
        old=edges0+[e for e in combinations(range(11),2) if e[1]>=6]
        P=frozenset((8,9,10))
        family=list(independent(11,old))
        w=max(map(len,family))
        maxima=sorted((s for s in family if len(s)==w),key=sorted)
        if len(maxima)>1:
            ties+=1
        improved={}
        for size in range(2,7):
            for contacts in combinations(range(6),size):
                C=frozenset(contacts)
                I=min(maxima,key=lambda s:len(s&C))
                # If w=1, a universal point would also be a maximum.
                if not I<=frozenset(range(6)):
                    continue
                starts+=1
                if I not in improved:
                    new=[(i,j) for i,j in old
                         if not ({i,j}<=P|I and {i,j}&P)]
                    improved[I]=list(independent(11,new))
                sets=improved[I]
                assert I|P in sets and max(map(len,sets))==w+3
                assert all(P<=J for J in sets if len(J)==w+3)
                eligible=[J for J in sets if not J&(P|(C-I))]
                J=min(eligible,key=lambda s:(-len(s),sorted(s)))
                assert I==J
                for eps in range(2):
                    z=9 if eps else 7
                    newC=(C-I)|{z}
                    assert len((I|P)&newC)==eps
                    for m in range(9):
                        q=6 if m%2 else 8
                        for h in range(m+1):
                            # Only membership of q affects the split.
                            for J in sets:
                                b=len(J)+tables[m,h,int(q in J)]
                                assert b<=w+3+(m+1)//2
                                if b==w+3+(m+1)//2:
                                    assert len(J)>=w+2
                                    assert not eps or z in J
                            splits+=1
    print("cores with multiple maxima:",ties)
    print("reconstructed:",starts,"split tests:",splits)


def weights():
    tests=triples=0
    for ell in (11,12):
        for m in range(8):
            for h in range(m+1):
                for contact in range(2):
                    i=4
                    q,z,r=ell+1,ell+2,ell+3
                    y=list(range(ell+4,ell+4+m))
                    weight={j:fib(ell+4-j) for j in range(1,ell+1)}
                    weight.update({q:1+contact,z:2,r:1})
                    weight.update({v:(fib(ell+3-i-j) if j<h else 1)
                                   for j,v in enumerate(y)})
                    edges=list(zip(range(1,ell),range(2,ell+1)))
                    edges.extend([(ell,z),(q,z),(z,r),(q,r)])
                    if contact:
                        edges.append((ell,q))
                    shortcut=[i]+y+[q]
                    edges.extend(e for j,e in enumerate(zip(shortcut,shortcut[1:]))
                                 if j!=h)
                    for b in weight:
                        near=[v if u==b else u for u,v in edges if u==b or v==b]
                        for a,c in permutations(near,2):
                            assert weight[a]+weight[b]>=weight[c]
                            triples+=1
                    Z,Y=fib(ell+3),fib(ell+2)
                    assert sum(weight[t] for t in range(1,ell+1))==2*Z+Y-5
                    assert sum(weight[t] for t in range(2,ell+1,2))==Z-3+int(ell%2==0)
                    tests+=1
    print("external graphs:",tests,"ordered triples:",triples)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    forcing()
    weights()
