#!/usr/bin/env python3
"""
Test:
1. Double-star arboricity <= 2 (E = D1 + D2) on Dodecahedron (n=20, m=30)
   and verify that D1_leaf < D1_mid < D2_mid < D2_leaf is a GOOD edge-labeling!
2. 2-forest layered good edge-labeling (E = F1 + F2, F1 < F2) on
   Pentagonal Icositetrahedron (n=38, m=60).
"""

import random
from collections import deque
from test_global_decomps import make_dodecahedron, make_pentagonal_icositetrahedron, DSU

def eval_gel(n, edges, perm):
    """Exact bitmask verifier for good edge-labeling. Returns collision count (0 = GOOD)."""
    r = [1 << v for v in range(n)]
    pen = 0
    for idx in perm:
        u, v = edges[idx]
        ru, rv = r[u], r[v]
        if ru & rv:
            pen += (ru & rv).bit_count()
        r[u] = ru | rv
        r[v] = rv | ru
    return pen

def check_double_star_forest(n, edges, indices):
    """
    Returns (is_valid, penalty, leaf_edges, mid_edges).
    A subgraph is a double-star forest iff it is acyclic AND every component has diameter <= 3
    (equivalently, every component has at most 2 vertices of degree >= 2, and if 2, they are adjacent).
    """
    adj = [[] for _ in range(n)]
    dsu = DSU(n)
    cyc = 0
    for idx in indices:
        u, v = edges[idx]
        if not dsu.union(u, v):
            cyc += 1
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    # Count non-leaf vertices per component
    comp_nonleaves = {}
    for v in range(n):
        if len(adj[v]) >= 2:
            root = dsu.find(v)
            comp_nonleaves.setdefault(root, []).append(v)
    diam_pen = 0
    mid_edges = []
    mid_set = set()
    for root, nl in comp_nonleaves.items():
        if len(nl) > 2:
            diam_pen += len(nl) - 2
        elif len(nl) == 2:
            u, v = nl[0], nl[1]
            # Find edge between u and v
            found = False
            for w, idx in adj[u]:
                if w == v:
                    mid_edges.append(idx)
                    mid_set.add(idx)
                    found = True
                    break
            if not found:
                diam_pen += 1
    leaf_edges = [idx for idx in indices if idx not in mid_set]
    pen = cyc * 3 + diam_pen
    return pen == 0, pen, leaf_edges, mid_edges

def search_dsa2(n, edges, name, restarts=100, steps=4000):
    m = len(edges)
    best = 10**9
    for r in range(restarts):
        col = [random.randint(0, 1) for _ in range(m)]
        def score(c):
            idx0 = [i for i in range(m) if c[i] == 0]
            idx1 = [i for i in range(m) if c[i] == 1]
            _, p0, _, _ = check_double_star_forest(n, edges, idx0)
            _, p1, _, _ = check_double_star_forest(n, edges, idx1)
            return p0 + p1
        cur = score(col)
        for s in range(steps):
            if cur == 0:
                idx0 = [i for i in range(m) if col[i] == 0]
                idx1 = [i for i in range(m) if col[i] == 1]
                _, _, l0, m0 = check_double_star_forest(n, edges, idx0)
                _, _, l1, m1 = check_double_star_forest(n, edges, idx1)
                perm = l0 + m0 + m1 + l1
                gel_pen = eval_gel(n, edges, perm)
                print(f"[{name}] FOUND dsa(G) <= 2! (restart {r}, step {s}) |D1|={len(idx0)} (mid={len(m0)}), |D2|={len(idx1)} (mid={len(m1)}), GEL collisions={gel_pen}")
                return True
            i = random.randrange(m)
            col[i] ^= 1
            nxt = score(col)
            if nxt <= cur or random.random() < 0.03:
                cur = nxt
                if cur < best:
                    best = cur
            else:
                col[i] ^= 1
    print(f"[{name}] dsa(G) <= 2 NOT found (best penalty={best})")
    return False

def search_2forest_layered_gel(n, edges, name, restarts=30, steps=5000):
    """
    Search for E = F1 + F2 (both forests) + internal orderings of F1, F2
    such that F1 < F2 is a GOOD edge-labeling!
    """
    m = len(edges)
    # First find a random 2-forest decomposition, then optimize internal orderings + swaps
    for r in range(restarts):
        # Greedy/SA to get a 2-forest decomposition first
        col = [random.randint(0, 1) for _ in range(m)]
        def cyc_pen(c):
            d = [DSU(n), DSU(n)]
            p = 0
            for i, (u, v) in enumerate(edges):
                if not d[c[i]].union(u, v):
                    p += 1
            return p
        cp = cyc_pen(col)
        for _ in range(2000):
            if cp == 0:
                break
            i = random.randrange(m)
            col[i] ^= 1
            ncp = cyc_pen(col)
            if ncp <= cp or random.random() < 0.05:
                cp = ncp
            else:
                col[i] ^= 1
        if cp != 0:
            continue
        f1 = [i for i in range(m) if col[i] == 0]
        f2 = [i for i in range(m) if col[i] == 1]
        random.shuffle(f1)
        random.shuffle(f2)
        cur = eval_gel(n, edges, f1 + f2)
        for s in range(steps):
            if cur == 0:
                print(f"[{name}] FOUND 2-forest layered GEL! (restart {r}, step {s}) |F1|={len(f1)}, |F2|={len(f2)}")
                return True
            # Swap two edges inside f1 or inside f2
            if random.random() < 0.5 and len(f1) >= 2:
                a, b = random.sample(range(len(f1)), 2)
                f1[a], f1[b] = f1[b], f1[a]
                nxt = eval_gel(n, edges, f1 + f2)
                if nxt <= cur or random.random() < 0.01:
                    cur = nxt
                else:
                    f1[a], f1[b] = f1[b], f1[a]
            elif len(f2) >= 2:
                a, b = random.sample(range(len(f2)), 2)
                f2[a], f2[b] = f2[b], f2[a]
                nxt = eval_gel(n, edges, f1 + f2)
                if nxt <= cur or random.random() < 0.01:
                    cur = nxt
                else:
                    f2[a], f2[b] = f2[b], f2[a]
    print(f"[{name}] 2-forest layered GEL not found in {restarts} restarts")
    return False

if __name__ == "__main__":
    random.seed(123)
    n, edges, name = make_dodecahedron()
    search_dsa2(n, edges, name, restarts=50, steps=3000)

    n2, edges2, name2 = make_pentagonal_icositetrahedron()
    search_2forest_layered_gel(n2, edges2, name2, restarts=20, steps=4000)
