from collections import deque

def bfs_best(n, edges, I_set, h):
    adj = [0]*n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    full = (1 << n) - 1
    s0 = full ^ (1 << h)
    par = {s0: None}
    mv = {}
    q = deque([s0])
    while q:
        s = q.popleft()
        holes = full ^ s
        for y in range(n):
            if not ((s >> y) & 1): continue
            xm = adj[y] & s
            zm = adj[y] & holes
            if not xm or not zm: continue
            for x in range(n):
                if not ((xm >> x) & 1): continue
                for z in range(n):
                    if not ((zm >> z) & 1): continue
                    ns = s ^ (1 << x) ^ (1 << y) ^ (1 << z)
                    if ns not in par:
                        par[ns] = s
                        mv[ns] = (z, y, x)
                        q.append(ns)
    I_mask = sum(1 << u for u in I_set)
    best = 0; best_s = None
    for s in par:
        if (s & ~I_mask) == 0:
            c = s.bit_count()
            if c > best:
                best = c; best_s = s
    seq = []
    cur = best_s
    while par[cur] is not None:
        seq.append(mv[cur])
        cur = par[cur]
    return best, best_s, seq

# Check Hub-Star(k=6):
k = 6
n = 2 * k + 2
edges = [(0, v) for v in range(k+1, n)] + [(i+1, k+1) for i in range(k)] + [(i+1, k+2+i) for i in range(k)]
I_set = set(range(k+1, n))
b, bs, seq = bfs_best(n, edges, I_set, k+1)
print(f"Hub-Star(k=6) best={b}/{k+1} S={[i for i in range(n) if (bs>>i)&1]}")
for z, y, x in seq:
    print(f"  {z} -> ({y}, {x})")
