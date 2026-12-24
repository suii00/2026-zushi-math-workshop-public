"""Sprint 4 probes for Problem 13 (Fool's Solitaire on trees).

Usage:  python3 probe.py slack 14      # Fs(T) - ceil((alpha+1)/2) over all trees, n = 2..14
        python3 probe.py parity 11     # dead route: keep I within one colour class
        python3 probe.py weighted 11   # dead route: keep half of every maximal independent set
        python3 probe.py core 12       # edge-sum and P2 with overlap inside the core, all trees
        python3 probe.py graphs 6      # same edge-sum check on all labelled connected graphs
Pure Python, no dependencies. Exhaustive search over peg configurations (bitmasks).
"""
import sys, itertools
from collections import Counter
sys.setrecursionlimit(10000)
pc = lambda x: bin(x).count("1")
def rooted_level_seqs(n):
    # Beyer-Hedetniemi: generate all rooted trees as level sequences
    L = list(range(n))
    yield tuple(L)
    while True:
        p = n-1
        while p>0 and L[p]==1: p-=1
        if p==0: return
        q = p-1
        while L[q]!=L[p]-1: q-=1
        for i in range(p,n): L[i]=L[i-(p-q)]
        yield tuple(L)

def adj_from_levels(L):
    n=len(L); adj=[[] for _ in range(n)]; stack=[]
    for i,l in enumerate(L):
        while len(stack)>l: stack.pop()
        if stack:
            adj[i].append(stack[-1]); adj[stack[-1]].append(i)
        stack.append(i)
    return adj

def canon(adj):
    n=len(adj)
    # centers
    deg=[len(a) for a in adj]; leaves=[i for i in range(n) if deg[i]<=1]; rem=n
    while rem>2:
        rem-=len(leaves); new=[]
        for l in leaves:
            for w in adj[l]:
                deg[w]-=1
                if deg[w]==1: new.append(w)
            deg[l]=0
        leaves=new
    def enc(v,p):
        return "("+"".join(sorted(enc(w,v) for w in adj[v] if w!=p))+")"
    return min(enc(c,-1) for c in leaves) if n>1 else "()"

def free_trees(n):
    seen=set()
    for L in rooted_level_seqs(n):
        adj=adj_from_levels(L); c=canon(adj)
        if c not in seen:
            seen.add(c); yield adj

def alpha(adj):
    n=len(adj)
    def go(v,p):
        inc=1; exc=0
        for w in adj[v]:
            if w!=p:
                a,b=go(w,v); inc+=b; exc+=max(a,b)
        return inc,exc
    return max(go(0,-1))

def moves(adj):
    mv=[]
    for y in range(len(adj)):
        for x in adj[y]:
            for z in adj[y]:
                if x!=z: mv.append((1<<x,1<<y,1<<z))
    return mv

def reach(adj,start):
    mv=moves(adj); seen={start}; st=[start]
    while st:
        s=st.pop()
        for x,y,z in mv:
            if s&x and s&y and not s&z:
                t=s^x^y^z
                if t not in seen: seen.add(t); st.append(t)
    return seen

def terminal_sets(adj,start):
    mv=moves(adj)
    return [s for s in reach(adj,start) if not any(s&x and s&y and not s&z for x,y,z in mv)]

def fs_from(adj,h):
    n=len(adj); full=(1<<n)-1
    return max(bin(s).count("1") for s in terminal_sets(adj,full^(1<<h)))

def edges(adj): return [(i,j) for i in range(len(adj)) for j in adj[i] if i<j]

def ind_sets(adj, maximum=True):
    """Maximum independent sets (maximum=True) or all maximal ones, as bitmasks."""
    n = len(adj); nb = [sum(1 << w for w in adj[v]) for v in range(n)]; res = []
    def rec(v, cur, forb):
        if v == n:
            if all((cur >> x) & 1 or (nb[x] & cur) for x in range(n)): res.append(cur)
            return
        if not (forb >> v) & 1: rec(v + 1, cur | 1 << v, forb | nb[v])
        rec(v + 1, cur, forb)
    rec(0, 0, 0)
    if maximum:
        a = max(pc(s) for s in res); res = [s for s in res if pc(s) == a]
    return res

def colour_classes(adj):
    n = len(adj); col = [-1] * n; col[0] = 0; st = [0]
    while st:
        v = st.pop()
        for w in adj[v]:
            if col[w] < 0: col[w] = 1 - col[v]; st.append(w)
    return [sum(1 << v for v in range(n) if col[v] == c) for c in (0, 1)]

def all_terminals(adj):
    n = len(adj); full = (1 << n) - 1
    return [sorted(set(terminal_sets(adj, full ^ (1 << h))), key=lambda s: -pc(s)) for h in range(n)]

def core_checks(adj, T):
    """Returns (#edges failing plain edge-sum, #edges failing core-overlap edge-sum,
    #vertices failing core-overlap P2)."""
    n = len(adj); full = (1 << n) - 1
    MIS = ind_sets(adj); a = pc(MIS[0]); core = full
    for I in MIS: core &= I
    A = full & ~core; plain = bad = badv = 0
    for (u, v) in edges(adj):
        if not any(pc(s) + pc(t) >= a for s in T[u] for t in T[v]): plain += 1
        if not any(pc(s) + pc(t) >= a and (s & t & A) == 0 for s in T[u] for t in T[v]): bad += 1
    for r in range(n):
        if not any(pc(s) + pc(t) >= a + 1 and (s & t & A) == 0
                   for w in adj[r] for s in T[r] for t in T[w]): badv += 1
    return plain, bad, badv

def main():
    mode, N = sys.argv[1], int(sys.argv[2])
    if mode == "graphs":
        for n in range(3, N + 1):
            pairs = list(itertools.combinations(range(n), 2)); g = e = p = b = 0
            for mask in range(1 << len(pairs)):
                adj = [[] for _ in range(n)]
                for i, (x, y) in enumerate(pairs):
                    if mask >> i & 1: adj[x].append(y); adj[y].append(x)
                seen = {0}; st = [0]
                while st:
                    x = st.pop()
                    for y in adj[x]:
                        if y not in seen: seen.add(y); st.append(y)
                if len(seen) < n: continue
                g += 1; e += len(edges(adj)); r = core_checks(adj, all_terminals(adj)); p += r[0]; b += r[1]
            print(n, "labelled connected graphs", g, "edges", e, "plain edge-sum fails", p,
                  "core-overlap edge-sum fails", b, flush=True)
        return
    for n in range(2, N + 1):
        if mode == "slack":
            c = Counter(); worst = None
            for adj in free_trees(n):
                a = alpha(adj); F = max(fs_from(adj, h) for h in range(n)); c[F - (a + 2) // 2] += 1
                if worst is None or F / a < worst[0]: worst = (F / a, F, a, edges(adj))
            print(n, "slack histogram", sorted(c.items()), "min Fs/alpha", worst, flush=True)
        elif mode == "parity":
            bad = 0
            for adj in free_trees(n):
                T = set().union(*all_terminals(adj)); A = colour_classes(adj)
                if not any(all(any(s & (I & A[c]) == (I & A[c]) for s in T) for c in (0, 1)) for I in ind_sets(adj)):
                    bad += 1
            print(n, "trees where no maximum independent set I has both I∩A0 and I∩A1 retainable:", bad, flush=True)
        elif mode == "weighted":
            bad = 0
            for adj in free_trees(n):
                T = set().union(*all_terminals(adj))
                bad += sum(1 for J in ind_sets(adj, maximum=False) if 2 * max(pc(s & J) for s in T) < pc(J))
            print(n, "maximal independent sets J with no terminal S, |S∩J| >= |J|/2:", bad, flush=True)
        elif mode == "core":
            e = p = b = bv = 0
            for adj in free_trees(n):
                r = core_checks(adj, all_terminals(adj)); e += len(edges(adj)); p += r[0]; b += r[1]; bv += r[2]
            print(n, "edges", e, "plain edge-sum fails", p, "core-overlap edge-sum fails", b,
                  "core-overlap P2 fails (vertices)", bv, flush=True)

if __name__ == "__main__":
    main()
