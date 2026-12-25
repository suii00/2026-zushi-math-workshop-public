"""Construct both proofs' actual jump lists. Standard library, Python 3.12+."""
from collections import Counter
from dataclasses import dataclass
from functools import cache
from random import Random

stats=Counter()

@dataclass
class Plan:
    holes: set
    jumps: list
    pairs: list
    points: int=0
    spare: int|None=None
    def jump(self,a,b,c):
        self.jumps.append((a,b,c))
    def use(self,Q):
        self.jumps.extend(Q.jumps)
        self.pairs.extend(Q.pairs)
    def pair(self,c,m):
        self.pairs.append((c,m))

def check(adj,M,p,allowed=None):
    holes=set(p.holes)
    score=0
    assert allowed is None or holes<=allowed
    for a,b,c in p.jumps:
        assert a!=c and a in adj[b] and c in adj[b]
        assert allowed is None or {a,b,c}<=allowed
        assert a not in holes and b not in holes and c in holes
        holes.symmetric_difference_update((a,b,c))
        score+=(-1 if b in M else 1)
    used=set()
    for c,m in p.pairs:
        assert c not in M and m in M and c in adj[m]
        assert allowed is None or {c,m}<=allowed
        assert c not in holes and m in holes
        assert c not in used and m not in used
        used.update((c,m));score+=1
    p.points=score
    return holes,used

def branch(adj,M,kids,v,reserves):
    """P,R from the subtree with root v. kids is the downward adjacency."""
    assert v in M and kids[v]
    sub={u:branch(adj,M,kids,u,reserves) for x in kids[v] for u in kids[x] if kids[u]}
    region={v}|set(kids[v])
    for x in kids[v]:
        for u in kids[x]:
            region.update(sub[u][2] if u in sub else [u])
    m=len(region-M)
    groups={};special=[];even=[];a=[];b=[];c=[]
    def diff(u):return sub[u][0].points-sub[u][1].points
    for x in kids[v]:
        carry=[u for u in kids[x] if u in sub and sub[u][0].spare is not None]
        plain=sorted([u for u in kids[x] if u in sub and u not in carry],key=diff)
        groups[x]=plain,carry
        if not plain:
            (special if carry else b if kids[x] else c).append(x)
        else:(a if len(plain)%2 else even).append(x)
    assert len(c)<=1
    def delta(x):return diff(groups[x][0][0])
    a.sort(key=delta)
    other=a+b+c
    blocks=[]
    while len(other)>3:blocks.append(other[:3]);other=other[3:]
    plans=[]
    for mode in (0,1):
        p=Plan({v},[],[])
        plans.append(p)
        removed={x:gs[1][:] for x,gs in groups.items()}
        todo={x:gs[0][(1 if x in a else 2):] for x,gs in groups.items()}
        def carry(x,t):
            for u in removed.pop(x,[]):
                P=sub[u][0]
                p.jump(u,x,t);p.use(P);p.jump(P.spare,u,x)
                t=u;stats['handover']+=1
            return t
        def fill(x):
            u=groups[x][0][0]
            R=sub[u][1]
            z,=R.holes-{u}
            p.jump(z,u,x);p.use(R)
            return carry(x,u)
        def pairusers(x,l,h):
            if mode:l,h=h,l
            R=sub[l][1]
            z,=R.holes-{l}
            p.jump(z,l,x);p.use(R)
            t=carry(x,l)
            p.jump(h,x,t);p.use(sub[h][0])
            stats['pairusers']+=1
        def opened(x):
            left=todo.pop(x)
            for l,h in zip(left[::2],left[1::2]):pairusers(x,l,h)
        def initial(x):
            p.holes.add(x);opened(x)
        def advance(x):
            if x in a:
                u=groups[x][0][0]
                p.jump(u,x,carry(x,v));p.use(sub[u][0])
            else:
                assert x in b
                p.jump(kids[x][0],x,v)
            opened(x)
        def finish(x):
            if x in a:p.pair(x,fill(x))
        def one(x):
            if mode:
                initial(x);finish(x)
            elif x in c:p.pair(x,v)
            else:advance(x)
        def two(x,y):
            # x has the higher ordinary advantage.
            if mode:
                initial(x);advance(y)
                p.jump(v,x,fill(x))
            else:
                advance(x);p.jump(y,v,x);opened(y)
                finish(y);p.pair(x,v)
        def three(x,y,z,shift=False):
            if shift:initial(z)
            advance(x);p.jump(y,v,z if shift else x);opened(y)
            if shift:
                w=groups[z][0][0]
                p.jump(w,z,carry(z,v));p.use(sub[w][0])
            else:advance(z)
            if x in b:
                p.jump(v,x,kids[x][0]);finish(y)
            elif y in a:p.jump(v,y,fill(y))
            else:assert y in c
        def triple(block,last):
            A=[x for x in block if x in a];B=[x for x in block if x in b]
            C=[x for x in block if x in c]
            if B:
                x=B.pop(0)
                y,z=C+B+A
                if last and mode:
                    if len(A)==2:two(z,y)
                    else:one(z)
                elif mode:three(x,z,y)
                else:three(x,y,z)
            elif C:
                lo,hi=A
                if mode:two(hi,lo)
                else:three(hi,C[0],lo)
            else:
                lo,mid,hi=A
                if mode:three(hi,mid,lo,last)
                else:three(hi,lo,mid)
        for x in special:
            if mode and x==special[-1] and not even and not other:
                initial(x)
                u=removed[x].pop()
                R=sub[u][1];z,=R.holes-{u}
                p.jump(z,u,x);p.use(R)
                if removed[x]:
                    w=removed[x].pop()
                    p.jump(w,x,carry(x,u));p.use(sub[w][0])
                    stats['special-many']+=1
                else:
                    p.pair(x,u);stats['special-one']+=1
            else:p.jump(v,x,carry(x,v))
        for x in even:
            lo,hi=groups[x][0][:2]
            if mode and not other and x==even[-1]:
                initial(x);pairusers(x,lo,hi)
            else:
                if mode:lo,hi=hi,lo
                p.jump(hi,x,carry(x,v));p.use(sub[hi][0]);opened(x)
                R=sub[lo][1];z,=R.holes-{lo}
                p.jump(z,lo,x);p.use(R);p.jump(v,x,lo)
        for blk in blocks:triple(blk,False)
        if len(other)==1:one(other[0])
        elif len(other)==2:
            if other[1] in a:two(other[1],other[0])
            else:one(other[0])
        elif other:triple(other,True)
        assert not any(removed.values()) and not any(todo.values())
        holes,used=check(adj,M,p,region)
        if mode:
            assert len(p.holes)==2 and p.holes-{v}<=set(kids[v])
            assert v in holes and v not in used
        else:
            hP,uP=holes,used
            assert p.holes=={v}
    P,R=plans;W=P.points+R.points
    assert P.points>=R.points>=0
    assert W>=(len(kids[v])+1)//2+sum(Q.points+T.points for Q,T,_ in sub.values())
    stats['branches']+=1
    if reserves:
        slack=3*W-2*m
        assert slack>=-1
        if slack<0:
            assert len(other)==2 and P.points>R.points
            z=other[1]
            assert v not in hP and z not in hP|uP
            P.spare=z;stats['needed']+=1
    return P,R,region

def solve(adj,M,reserves=True,graph=None):
    """adj a tree, graph optional bipartite supergraph. Returns best prefix and retained count."""
    if graph is None:graph=adj
    C=set(range(len(adj)))-M
    assert C and M
    keep=set(C)
    for v in M:
        leaves=sorted(x for x in adj[v] if len(adj[x])==1)
        keep.difference_update(leaves[1:])
    s=len(keep)
    if s==1:return Plan(set(keep),[],[]),s
    core={v for v in M if len(adj[v]&keep)>1}
    z=max((x for x in keep if len(adj[x]&core)==1),key=lambda x:len(graph[x]))
    v,=adj[z]&core
    kids=[[] for _ in adj]
    def orient(t,parent):
        for u in sorted(adj[t]-{parent}):
            if u in keep|M:
                kids[t].append(u);orient(u,t)
    orient(v,z)
    P,R,region=branch(adj,M,kids,v,reserves)
    assert region-M==keep-{z}
    y,=R.holes-{v}
    right=Plan({z},[(y,v,z)],[(z,v)])
    right.use(R)
    left=Plan({v},[],[])
    if graph[z]-{v}:
        u=min(graph[z]-{v})
        left=Plan({u},[(v,z,u)],[])
        if u in region:stats['in-tree']+=1
    elif reserves:
        hp,up=check(graph,M,P,region)
        if v in hp-up:left.pair(z,v)
        else:assert 3*(P.points+R.points)-2*(s-1)>=1
    left.use(P)
    check(graph,M,left);check(graph,M,right)
    assert (right.holes<=C and left.holes<=M)
    g=max(left.points-1,right.points+1)
    assert g*4>=s-1+2*bool(graph[z]-{v})
    assert not reserves or g*3>=s
    stats['global']+=1
    return (left if left.points-1>=right.points+1 else right),s

def complete(adj,M,p):
    """Realize the final bound in the original graph; no use of maximum matching."""
    holes,_=check(adj,M,p)
    assert len(p.holes)==1
    occ=set(range(len(adj)))-holes
    goal=len(occ&M)-len(occ-M)+len(p.pairs)
    jumps=list(p.jumps)
    def jump(a,b,c):
        assert a!=c and a in adj[b] and c in adj[b]
        assert a in occ and b in occ and c not in occ
        jumps.append((a,b,c));occ.symmetric_difference_update((a,b,c))
    pairs=set(p.pairs)
    while True:
        t=next(((a,c,m) for c,m in sorted(pairs) for a in adj[c]&occ),None)
        if t is None:break
        a,c,m=t;jump(*t);pairs.remove((c,m))
    # On a connected graph any partial non-independent set with a hole
    # has a jump. Prefer jumping over C; if impossible, occupied C
    # touching M must have only full neighbours.
    def moves(mid):
        return next(((a,b,c) for b in sorted(mid&occ) for c in adj[b]-occ
                     for a in adj[b]&occ),None)
    def score():
        return len(M&occ)-len(occ-M)+sum(not (adj[c]&occ) for c in occ-M)
    assert score()>=goal
    while True:
        t=moves(occ-M) or moves(M)
        if t is None:break
        a,b,c=t
        old=score()
        jump(*t)
        if score()<old:
            i=min(adj[c]&occ)
            jump(i,c,b)
            if b not in M and adj[b]&occ:
                jump(min(adj[b]&occ),b,a)
        assert score()>=old
        assert score()>=goal
    assert len(occ)>=goal and all(not (adj[i]&occ) for i in occ)
    stats['full jumps']+=len(jumps)
    return jumps

@cache
def shapes(n):
    def forest(k,lo):
        if not k:yield ()
        for j in range(1,k+1):
            for t in shapes(j):
                if t>=lo:
                    for rest in forest(k-j,t):yield (t,*rest)
    return tuple(forest(n-1,()))

def encode(t):
    M=set();adj=[]
    def visit(t,side):
        x=len(adj);adj.append(set())
        if side:M.add(x)
        for sub in t:
            y=visit(sub,not side);adj[x].add(y);adj[y].add(x)
        return x
    visit(t,True)
    return adj,M

def test(adj,M,graph=None):
    for reserves in (True,False):
        p,s=solve(adj,M,reserves,graph)
        complete(adj if graph is None else graph,M,p)
    stats['instances']+=1

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    for n in range(2,14):
        for t in shapes(n):test(*encode(t))
        print(n,dict(stats),flush=True)
    rng=Random(20261225)
    for _ in range(1000):
        n=rng.randrange(14,101);M={0};adj=[set() for _ in range(n)]
        for j in range(1,n):
            i=rng.randrange(j);adj[i].add(j);adj[j].add(i)
            if i not in M:M.add(j)
        graph=[s.copy() for s in adj]
        for i in M:
            for j in set(range(n))-M:
                if rng.randrange(12)==0:graph[i].add(j);graph[j].add(i)
        test(adj,M,graph)
    print(dict(stats))
