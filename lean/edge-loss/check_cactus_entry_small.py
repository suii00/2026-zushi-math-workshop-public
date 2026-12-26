"""Direct small checks for a first cycle at the root in CactusEntry.md."""

from collections import Counter
from check_cactus_apex_small import boards, direct, square_stem
from check_cactus_cross_small import component
from check_small_fans import tables


def alternate(x,y,adj):
    # In a cactus there is at most one path from x to y avoiding edge xy.
    pending = [x]
    parent = {x:None}
    for v in pending:
        for u in adj[v]:
            if u not in parent and (v,u)!=(x,y):
                pending.append(u)
                parent[u] = v
    if y not in parent:
        return set()
    interior = set()
    while y!=x:
        interior.add(y)
        y = parent[y]
    return interior


def check():
    hits = Counter()
    for n in range(2,10):
        at,size,pair = tables(n)
        for edges in boards(n-1):
            alpha,_,forced = direct(n,edges)
            if forced:
                continue
            adj = [set() for _ in range(n)]
            contacts = set()
            independent = (1<<(1<<n))-1
            for u,v in edges:
                if u==0:
                    contacts.add(v)
                else:
                    adj[u].add(v)
                    adj[v].add(u)
                    independent &= ~pair[u,v]
            # Vertex zero is isolated after its incident edges are removed.
            maximum = independent & size[alpha+1]
            assert maximum and not maximum & ~at[0]
            bridges = [set() for _ in range(n)]
            cycles = [set() for _ in range(n)]
            for u,v in edges:
                if u:
                    path = alternate(u,v,adj)
                    if path:
                        cycle = path | {u}
                        for a in cycle:
                            cycles[a] |= cycle-{a}
                    else:
                        bridges[u].add(v)
                        bridges[v].add(u)
            reached = set().union(*(component(c,bridges) for c in contacts))
            for x in range(1,n):
                if x in contacts:
                    continue
                optional = bool(maximum & ~at[x])
                first_cycle = bool(cycles[x]&reached)
                first_bridge = x in reached and (len(adj[x])>=2 or optional)
                if not first_cycle and not first_bridge:
                    continue
                hits['cycle'] += first_cycle
                hits['bridge'] += first_bridge
                hits['either'] += 1
                earlier = (len(bridges[x]&contacts)>=2 or
                           (len(adj[x])>=3 and bool(bridges[x]&contacts)) or
                           (len(adj[x])>=2 and x in reached))
                hits['outside_cross'] += not earlier
                p = list(range(n))
                p[0],p[x] = x,0
                rooted = [tuple(sorted((p[u],p[v]))) for u,v in edges]
                a,m,_ = direct(n,rooted)
                assert a==alpha and 5*(a+m-n)<=n
                assert (5*(a+m-n)==n)==square_stem(n,rooted)
    print(dict(hits))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    check()
