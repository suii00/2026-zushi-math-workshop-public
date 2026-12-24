#!/usr/bin/env python3
"""
Test 2-forest layered GEL (F1 < F2) on:
1. 10 random 2-forest decompositions of Pentagonal Icositetrahedron (n=38, m=60)
2. Check if any 2-forest decomposition has a local (2,3) 5-cycle conflict!
3. Also test on a harder/larger planar girth-5 graph (e.g. Pentagonal Hexecontahedron n=92, m=150
   or random planar girth-5 graphs).
"""

import random
from test_global_decomps import make_dodecahedron, make_pentagonal_icositetrahedron, DSU
from test_dsa_and_2forest import eval_gel

def random_2forest(n, edges):
    m = len(edges)
    col = [random.randint(0, 1) for _ in range(m)]
    def cyc_pen(c):
        d = [DSU(n), DSU(n)]
        p = 0
        for i, (u, v) in enumerate(edges):
            if not d[c[i]].union(u, v):
                p += 1
        return p
    cp = cyc_pen(col)
    for _ in range(5000):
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
        return None
    f1 = [i for i in range(m) if col[i] == 0]
    f2 = [i for i in range(m) if col[i] == 1]
    return f1, f2

def optimize_internal(n, edges, f1, f2, steps=6000):
    f1 = f1[:]
    f2 = f2[:]
    random.shuffle(f1)
    random.shuffle(f2)
    cur = eval_gel(n, edges, f1 + f2)
    for s in range(steps):
        if cur == 0:
            return True, s
        if random.random() < 0.5 and len(f1) >= 2:
            a, b = random.sample(range(len(f1)), 2)
            f1[a], f1[b] = f1[b], f1[a]
            nxt = eval_gel(n, edges, f1 + f2)
            if nxt <= cur or random.random() < 0.005:
                cur = nxt
            else:
                f1[a], f1[b] = f1[b], f1[a]
        elif len(f2) >= 2:
            a, b = random.sample(range(len(f2)), 2)
            f2[a], f2[b] = f2[b], f2[a]
            nxt = eval_gel(n, edges, f1 + f2)
            if nxt <= cur or random.random() < 0.005:
                cur = nxt
            else:
                f2[a], f2[b] = f2[b], f2[a]
    return False, cur

def test_graph(n, edges, name, trials=15):
    ok_count = 0
    for t in range(trials):
        res = random_2forest(n, edges)
        if res is None:
            print(f"[{name}] trial {t}: failed to find 2-forest")
            continue
        f1, f2 = res
        ok, info = optimize_internal(n, edges, f1, f2, steps=5000)
        if ok:
            ok_count += 1
        print(f"[{name}] trial {t}: |F1|={len(f1)}, |F2|={len(f2)} -> {'GOOD in '+str(info)+' steps' if ok else 'FAIL (min pen='+str(info)+')'}")
    print(f"[{name}] Summary: {ok_count}/{trials} random 2-forests admitted a layered GEL!\n")

if __name__ == "__main__":
    random.seed(7)
    for builder in [make_dodecahedron, make_pentagonal_icositetrahedron]:
        n, edges, name = builder()
        test_graph(n, edges, name, trials=10)
