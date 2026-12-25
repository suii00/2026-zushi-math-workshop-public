"""Independent upper-bound check for Unique2.md by reverse reachability.

No isomorphism rejection is based on guessing a permutation. A difference
of rooted colour histograms suffices to reject, including after changes.
"""
from itertools import combinations
from collections import deque


def make_graph(tree,r):
    n = (12 if tree else 11) + r
    h = n-r
    paths = ([(0,1,2), (2,3,4,5), (2,6,7,8), (0,9,10,11)] if tree else
             [(0,1,2,3,4,5,2), (0,6,7,8,9,10,7)])
    paths.append((0,*range(h,n)))
    edges = {tuple(sorted(e)) for path in paths for e in zip(path,path[1:])}
    root = paths[-1][-1]
    return n,edges,root


def graph(n,edges):
    g = [0]*n
    for a,b in edges:
        g[a] |= 1<<b
        g[b] |= 1<<a
    return g


def bits(s):
    while s:
        yield (s&-s).bit_length()-1
        s &= s-1


def indistinguishable(n,e,f,root):
    # Refine both rooted colourings with the same dictionary.
    g,h = graph(n,e),graph(n,f)
    x=y=[int(i==root) for i in range(n)]
    while True:
        palette = {}
        def refine(adj,colors):
            r=[]
            for i in range(n):
                key=(colors[i],tuple(sorted(colors[j] for j in bits(adj[i]))))
                r.append(palette.setdefault(key,len(palette)))
            return r
        u,v=refine(g,x),refine(h,y)
        if sorted(u)!=sorted(v):
            return False
        if len(set(x))==len(set(u)):
            return True
        x,y = u,v


def check(n,edges,root,goal,h):
    # Try to reach the goal with final discretized hole value < h.
    g = graph(n,edges)
    top = 1<<root
    full = (1<<n)-1
    assert all(not (g[i]&goal) for i in bits(goal))
    sources=[[] for _ in range(n)]
    for b in range(n):
        for a,c in combinations(bits(g[b]),2):
            sources[a].append((1<<c)|(1<<b))
            sources[c].append((1<<a)|(1<<b))

    def undo(s):
        for c in bits(s):
            for ab in sources[c]:
                if s&ab == 0:
                    yield (s^(1<<c))|ab

    unreachable=-1
    cap=[unreachable]*(1<<n)
    cap[goal]=h-1
    stack=deque([goal])
    before=set()

    def include(s,bound):
        if bound>cap[s]:
            assert bound<=h-1+s.bit_count()-goal.bit_count()
            cap[s]=bound
            stack.append(s)

    while stack:
        s=stack.pop()
        v=cap[s]
        for t in undo(s):
            include(t,v)
        t=s^top
        if s&top:
            # F could be the first inward move.
            if v>=3:
                before.add(t)
                include(t,v-3)
        else:
            # E could be the first outward move only from a full head.
            if v>=2:
                assert t!=full
                include(t,v)
            for j in bits(g[root]):
                u=t^(1<<j)
                if s>>j&1:
                    if v>=2:
                        before.add(u)
                        include(u,v-2)
                else:
                    # R could be the first outward move from a full head.
                    assert u!=full
                    include(u,v+2)
    stack=list(before)
    while stack:
        s=stack.pop()
        assert s.bit_count()!=n-1
        for t in undo(s):
            if t not in before:
                before.add(t)
                stack.append(t)
    return sum(i>=0 for i in cap)


def main():
    for tree in [True,False]:
        n,edges,root=make_graph(tree,0)
        g=graph(n,edges)
        maximum=max(s.bit_count() for s in range(1<<n)
                    if all(not(g[i]&s) for i in bits(s)))
        goal,=[s for s in range(1<<n) if s.bit_count()==maximum
               and all(not(g[i]&s) for i in bits(s))]
        assert maximum==(7 if tree else 6)
        print("T" if tree else "C","base",check(n,edges,root,goal,9))
        for r in range(5):
            n,edges,root=make_graph(tree,r)
            added=sum(1<<i for i in range(n-r,n,2))
            final=goal|added
            survivors=[]
            for pos in combinations(range(n),2):
                if pos in edges or (r and root not in pos):
                    continue
                for neg in sorted(edges):
                    if r and root not in neg:
                        continue
                    if not indistinguishable(n,edges,edges-{neg}|{pos},root):
                        continue
                    if all(final>>i&1 for i in pos):
                        survivors.append('clash')
                        continue
                    assert not r or (r==4 and tree)
                    h=17 if r else 9 if tree else 5
                    survivors.append(check(n,edges|{pos},root,final,h))
            print(r,survivors)
            want=6 if not r else 3 if tree and r==4 else 0
            assert len(survivors)==want


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Assertions are required")
    main()
