# 独立検算: G_{p,q}（三角形 u,v,w に葉）と H=G-uv の Fool's Solitaire 数を全探索
import sys
from functools import lru_cache
def F(n,edges):
    adj=[set() for _ in range(n)]
    for a,b in edges: adj[a].add(b); adj[b].add(a)
    jumps=[(x,y,z) for y in range(n) for x in adj[y] for z in adj[y] if x!=z]
    @lru_cache(None)
    def best(state):
        m=-1
        for x,y,z in jumps:
            if state>>x&1 and state>>y&1 and not state>>z&1:
                m=max(m,best(state^(1<<x)^(1<<y)^(1<<z)))
        return bin(state).count('1') if m<0 else m
    full=(1<<n)-1
    return max(best(full^(1<<h)) for h in range(n))
ok=True
for p in range(1,5):
    for q in range(p,5):
        u,v,w=0,1,2; e=[(u,v),(v,w),(u,w)]+[(u,3+i) for i in range(p)]+[(v,3+p+j) for j in range(q)]
        n=3+p+q; fg=F(n,e); fh=F(n,[x for x in e if x!=(u,v)])
        print(p,q,"n=",n,"F(G)=",fg,"F(H)=",fh); ok&=(fg==p+q+1 and fh==p+q)
print("ALL MATCH" if ok else "MISMATCH")
