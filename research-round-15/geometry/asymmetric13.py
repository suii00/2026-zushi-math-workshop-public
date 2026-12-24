"""Construct extremal games for the two-sided tree with arbitrary branch counts."""
from functools import lru_cache
from itertools import product

# Coordinates for 2 leaves per branch: hubs 0,1, central vertex 2,
# branch j has root 3+3*j and its next two vertices are leaves.
BASE = {
 (1,1):(2,[(3,0,2),(1,2,0),(8,6,1)]),
 (1,2):(0,[(1,2,0),(3,0,2),(8,6,1),(9,1,6),(7,6,8)]),
 (1,3):(0,[(1,2,0),(3,0,2),(8,6,1),(9,1,6),(13,12,1),(1,6,8)]),
 (2,2):(0,[(4,3,0),(6,0,3),(1,2,0),(0,3,4),(10,9,1),(12,1,2)]),
 (2,3):(2,[(3,0,2),(1,2,0),(6,0,2),(10,9,1),(12,1,9),(16,15,1),(1,9,10)]),
 (3,3):(0,[(1,2,0),(9,0,2),(4,3,0),(6,0,3),(5,3,4),(13,12,1),(18,1,12),(16,15,1),(1,12,13)]),
}

def game(p,q,leaves,exhaustive=False):
    rem = [1+(i-1)%3 for i in (p,q)]
    sides = sorted(range(2),key=rem.__getitem__)
    sizes = [p,q]
    roots=[[],[]]
    base={0:sides[0],1:sides[1],2:2}
    nxt=3
    base_idx=3
    edges={frozenset((0,2)),frozenset((1,2))}
    for side in sides:
        for j in range(sizes[side]):
            u=nxt; k=leaves[side][j]; nxt+=k+1
            edges.add(frozenset((side,u)))
            edges.update(frozenset((u,l)) for l in range(u+1,nxt))
            roots[side].append(u)
            if j<rem[side]:
                for i in range(3): base[base_idx+i]=u+i
                base_idx+=3
    hole,seq=BASE[tuple(sorted(rem))]
    board=set(range(nxt))-{base[hole]}
    def jump(u,v,w):
        assert frozenset((u,v)) in edges and frozenset((v,w)) in edges
        assert {u,v}<=board and w not in board
        board.difference_update((u,v));board.add(w)
    pending={0,1}
    for triple in seq:
        for h in tuple(pending):
            if h in board: continue
            extra=roots[h][rem[h]:]
            for j in range(0,len(extra),3):
                u,v,w=extra[j:j+3]
                for move in ((u+1,u,h),(v,h,u),(w+1,w,h),(h,u,u+1)):jump(*move)
            pending.remove(h)
        jump(*(base[x] for x in triple))
    assert not pending and not any(e<=board for e in edges)
    bound=sum(map(sum,leaves))+(5-p-q)//3
    assert len(board)==bound
    if exhaustive:
        adj=[[] for _ in range(nxt)]
        for edge in edges:
            u,v=edge
            adj[u].append(v);adj[v].append(u)
        moves=[(1<<u | 1<<v,1<<w) for v,row in enumerate(adj) for u in row for w in row if u!=w]
        @lru_cache(None)
        def optimum(mask):
            children=[(mask^uv)|w for uv,w in moves if mask&uv==uv and not mask&w]
            return max(map(optimum,children)) if children else bin(mask).count('1')
        full=(1<<nxt)-1
        assert max(optimum(full^(1<<hole)) for hole in range(nxt))==bound
    return bound

if __name__=="__main__":
    for p,q in BASE:
        print("exact base",p,q,game(p,q,[[2]*p,[2]*q],True))
    for p,q in product(range(1,19),repeat=2):
        game(p,q,[[2+(i+j)%3 for i in range(s)] for j,s in enumerate((p,q))])
    print("324 heterogeneous games replayed, 1 <= p,q <= 18")
