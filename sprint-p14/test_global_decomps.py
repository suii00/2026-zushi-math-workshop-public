#!/usr/bin/env python3
"""
Test global non-discharging decompositions on planar girth-5 graphs:
1. Dodecahedron (n=20, m=30)
2. Pentagonal Icositetrahedron (n=38, m=60)
3. Truncated Icosahedron / Fullerene C60? (n=60, m=90)

Tests:
- Orthogonal 2-forest decomposition: E = R + B, both forests, |C_R cap C_B| <= 1
  (equivalently: no cycle is 1 path in R + 1 path in B).
- 2-layer labeling with smart internal orderings (E_odd < E_even in each forest).
"""

import random
import sys
from collections import deque

def make_dodecahedron():
    # Standard 20-vertex dodecahedron
    edges = [
        # Outer 5-cycle: 0-1-2-3-4
        (0,1),(1,2),(2,3),(3,4),(4,0),
        # Spokes to middle 10-cycle: 5..14
        (0,5),(1,7),(2,9),(3,11),(4,13),
        # Middle 10-cycle: 5-6-7-8-9-10-11-12-13-14
        (5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,12),(12,13),(13,14),(14,5),
        # Spokes to inner 5-cycle: 15..19
        (6,15),(8,16),(10,17),(12,18),(14,19),
        # Inner 5-cycle: 15-16-17-18-19
        (15,16),(16,17),(17,18),(18,19),(19,15),
    ]
    return 20, edges, "Dodecahedron"

def make_pentagonal_icositetrahedron():
    # Dual of snub cube (24 faces -> 24 vertices? No, snub cube has 24 vertices, 60 edges, 38 faces!)
    # Dual of snub cube has n=38 vertices, m=60 edges, 24 pentagonal faces!
    # 6 vertices of degree 4 (from the 6 square faces of snub cube),
    # 32 vertices of degree 3 (from the 32 triangular faces of snub cube).
    # Let's construct it explicitly via the snub cube's dual or octahedral symmetry!
    # Actually, let's check if p14_solver.cpp already has it, or build it cleanly via 3D coords of snub cube.
    # Tribonacci constant t: t^3 - t^2 - t - 1 = 0 => t ≈ 1.8392867552141612
    t = 1.8392867552141612
    # Snub cube vertices: even permutations of (±1, ±1/t, ±t) with even number of minus signs,
    # and odd permutations with odd number of minus signs.
    import itertools
    vals = [1.0, 1.0/t, t]
    verts = []
    for perm in itertools.permutations([0, 1, 2]):
        # parity of perm
        inv = sum(1 for i in range(3) for j in range(i+1, 3) if perm[i] > perm[j])
        parity = inv % 2
        for signs in itertools.product([1, -1], repeat=3):
            neg = sum(1 for s in signs if s == -1) % 2
            if neg == parity:
                verts.append((signs[0]*vals[perm[0]], signs[1]*vals[perm[1]], signs[2]*vals[perm[2]]))
    assert len(verts) == 24
    # Find edge length (min pairwise distance)
    dists = []
    for i in range(24):
        for j in range(i+1, 24):
            d2 = sum((verts[i][k]-verts[j][k])**2 for k in range(3))
            dists.append((d2, i, j))
    dists.sort()
    min_d2 = dists[0][0]
    sc_adj = [set() for _ in range(24)]
    sc_edges = []
    for d2, i, j in dists:
        if d2 < min_d2 * 1.05:
            sc_adj[i].add(j)
            sc_adj[j].add(i)
            sc_edges.append((i, j))
    assert len(sc_edges) == 60
    # Find faces of snub cube: 32 triangles and 6 squares
    faces = set()
    # Triangles
    for i in range(24):
        for j in sc_adj[i]:
            if j > i:
                for k in sc_adj[i] & sc_adj[j]:
                    if k > j:
                        faces.add(tuple(sorted([i, j, k])))
    # Squares: 4-cycles with no chord
    for i in range(24):
        for j in sc_adj[i]:
            for k in sc_adj[j]:
                if k != i and k not in sc_adj[i]:
                    for l in sc_adj[k] & sc_adj[i]:
                        if l != j and l not in sc_adj[j]:
                            faces.add(tuple(sorted([i, j, k, l])))
    faces = sorted(faces)
    assert len(faces) == 38, f"Expected 38 faces, got {len(faces)}"
    # Dual edges: two faces share an edge of sc_edges
    face_edges = []
    for f in faces:
        fe = set()
        for idx1 in range(len(f)):
            for idx2 in range(idx1+1, len(f)):
                u, v = f[idx1], f[idx2]
                if v in sc_adj[u]:
                    fe.add((min(u,v), max(u,v)))
        face_edges.append(fe)
    edge_to_faces = {}
    for fi, fe in enumerate(face_edges):
        for e in fe:
            edge_to_faces.setdefault(e, []).append(fi)
    dual_edges = []
    for e, flist in edge_to_faces.items():
        assert len(flist) == 2
        dual_edges.append((min(flist[0], flist[1]), max(flist[0], flist[1])))
    assert len(dual_edges) == 60
    return 38, dual_edges, "Pentagonal Icositetrahedron"

def check_girth(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    best = 10**9
    for s in range(n):
        dist = [-1]*n
        par = [-1]*n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if 2*dist[u] + 1 >= best:
                break
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    par[v] = u
                    q.append(v)
                elif par[u] != v:
                    best = min(best, dist[u] + dist[v] + 1)
    return best

class DSU:
    def __init__(self, n):
        self.p = list(range(n))
    def find(self, x):
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x
    def union(self, a, b):
        ra, rb = self.find(a), self.find(b)
        if ra == rb:
            return False
        self.p[ra] = rb
        return True

def eval_orthogonal_2forest(n, edges, color):
    """
    Returns (cycles_penalty, overlap_penalty).
    0, 0 iff R and B are both forests AND every C_R, C_B intersect in <= 1 vertex.
    """
    dsu = [DSU(n), DSU(n)]
    cyc_pen = 0
    for idx, (u, v) in enumerate(edges):
        c = color[idx]
        if not dsu[c].union(u, v):
            cyc_pen += 1
    seen = set()
    ov_pen = 0
    for v in range(n):
        pair = (dsu[0].find(v), dsu[1].find(v))
        if pair in seen:
            ov_pen += 1
        else:
            seen.add(pair)
    return cyc_pen, ov_pen

def search_orthogonal_2forest(n, edges, name, restarts=200, steps=4000):
    m = len(edges)
    best_total = 10**9
    best_pair = None
    best_col = None
    for r in range(restarts):
        col = [random.randint(0, 1) for _ in range(m)]
        cp, op = eval_orthogonal_2forest(n, edges, col)
        cur = cp * 3 + op
        for s in range(steps):
            if cur == 0:
                print(f"[{name}] FOUND orthogonal 2-forest decomposition! (restart {r}, step {s})")
                return True, col
            i = random.randrange(m)
            col[i] ^= 1
            ncp, nop = eval_orthogonal_2forest(n, edges, col)
            nxt = ncp * 3 + nop
            if nxt <= cur or random.random() < 0.02:
                cur, cp, op = nxt, ncp, nop
                if cur < best_total:
                    best_total = cur
                    best_pair = (cp, op)
                    best_col = col[:]
            else:
                col[i] ^= 1
    print(f"[{name}] NOT found in {restarts} restarts. Best: cyc={best_pair[0]}, overlap={best_pair[1]}")
    return False, best_col

if __name__ == "__main__":
    random.seed(42)
    for builder in [make_dodecahedron, make_pentagonal_icositetrahedron]:
        n, edges, name = builder()
        g = check_girth(n, edges)
        print(f"{name}: n={n}, m={len(edges)}, girth={g}")
        search_orthogonal_2forest(n, edges, name, restarts=50, steps=2000)
