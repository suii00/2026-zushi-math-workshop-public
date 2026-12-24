#!/usr/bin/env python3
"""
Analyze 2-forest decompositions E = F1 + F2 on Pentagonal Icositetrahedron (n=38, m=60):
1. Count all 2-segment cycles (P1 in F1, P2 in F2) and their (|P1|, |P2|) distribution.
2. Check how many collisions remain under DETERMINISTIC alternating depth-parity labeling
   (E_odd < E_even in F1 and F2).
3. Check if a bad 2-forest decomposition (with conflicting (2,3) 5-cycles) exists!
"""

import random
from collections import deque, Counter
from test_global_decomps import make_dodecahedron, make_pentagonal_icositetrahedron, DSU
from test_dsa_and_2forest import eval_gel
from test_2forest_trials import random_2forest

def bfs_alternating_order(n, edges, indices, odd_first=True):
    adj = [[] for _ in range(n)]
    for idx in indices:
        u, v = edges[idx]
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    vis = [False]*n
    odd_edges = []
    even_edges = []
    for s in range(n):
        if vis[s] or not adj[s]:
            continue
        vis[s] = True
        q = deque([(s, 0)])
        while q:
            u, d = q.popleft()
            for v, idx in adj[u]:
                if not vis[v]:
                    vis[v] = True
                    if (d + 1) % 2 == 1:
                        odd_edges.append(idx)
                    else:
                        even_edges.append(idx)
                    q.append((v, d + 1))
    return (odd_edges + even_edges) if odd_first else (even_edges + odd_edges)

def find_all_2segment_cycles(n, edges, f1, f2):
    """Find all simple cycles consisting of 1 path in F1 and 1 path in F2."""
    def build_forest_paths(indices):
        adj = [[] for _ in range(n)]
        for idx in indices:
            u, v = edges[idx]
            adj[u].append((v, idx))
            adj[v].append((u, idx))
        # For each pair (u, v) in same component, store path vertices and edges
        paths = {}
        for s in range(n):
            par = {s: None}
            par_e = {}
            q = deque([s])
            while q:
                u = q.popleft()
                for v, idx in adj[u]:
                    if v not in par:
                        par[v] = u
                        par_e[v] = idx
                        q.append(v)
            for t in par:
                if t > s:
                    # reconstruct
                    vs = []
                    es = []
                    cur = t
                    while cur != s:
                        vs.append(cur)
                        es.append(par_e[cur])
                        cur = par[cur]
                    vs.append(s)
                    paths[(s, t)] = (set(vs[1:-1]), es)
        return paths

    p1 = build_forest_paths(f1)
    p2 = build_forest_paths(f2)
    cycles = []
    for pair in p1:
        if pair in p2:
            int1, es1 = p1[pair]
            int2, es2 = p2[pair]
            if int1.isdisjoint(int2):
                cycles.append((pair, es1, es2))
    return cycles

if __name__ == "__main__":
    random.seed(42)
    n, edges, name = make_pentagonal_icositetrahedron()
    for trial in range(5):
        f1, f2 = random_2forest(n, edges)
        cycles = find_all_2segment_cycles(n, edges, f1, f2)
        lens = Counter((len(e1), len(e2)) for _, e1, e2 in cycles)
        # Test all 4 combinations of odd_first/even_first
        best_alt = 10**9
        for o1 in [True, False]:
            for o2 in [True, False]:
                ord1 = bfs_alternating_order(n, edges, f1, o1)
                ord2 = bfs_alternating_order(n, edges, f2, o2)
                pen = eval_gel(n, edges, ord1 + ord2)
                best_alt = min(best_alt, pen)
        print(f"Trial {trial}: |F1|={len(f1)}, |F2|={len(f2)}, #2-seg cycles={len(cycles)}, best_alt_pen={best_alt}")
        print(f"   (|P1|, |P2|) counts: {dict(sorted(lens.items()))}")
