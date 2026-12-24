"""Problem 01 (Round 12): Exact minimality of (n=6, m=8) counterexamples to the
Ehrenborg-Steingrimsson (1996) Q9.1 converse / Horrocks (2010) Q29 over all simple
graphs (connected AND disconnected) on {0,1}^n (and n=5 on {0,1,2}^5)."""
from itertools import combinations, permutations


def canonical_graph(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    best = None
    for p in permutations(range(n)):
        code = 0
        bit = 0
        for i in range(n):
            for j in range(i + 1, n):
                if (adj[p[i]] >> p[j]) & 1:
                    code |= 1 << bit
                bit += 1
        if best is None or code < best:
            best = code
    return best


def is_connected(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    seen = {0}
    st = [0]
    while st:
        u = st.pop()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                st.append(w)
    return len(seen) == n


def check_doubling_box(n, edges, max_x=1):
    base = 2 * max_x + 1
    N = base ** n
    pw = [base ** i for i in range(n)]
    isP = [False] * N
    isP[0] = True
    for k in range(1, N):
        c = [(k // pw[i]) % base for i in range(n)]
        has_p = False
        for i in range(n):
            for d in range(1, c[i] + 1):
                if isP[k - d * pw[i]]:
                    has_p = True
                    break
            if has_p:
                break
        if not has_p:
            for u, v in edges:
                cu, cv = c[u], c[v]
                if cu >= 1 and cv >= 1:
                    for du in range(1, cu + 1):
                        for dv in range(1, cv + 1):
                            if isP[k - du * pw[u] - dv * pw[v]]:
                                has_p = True
                                break
                        if has_p:
                            break
                if has_p:
                    break
        isP[k] = not has_p
    viols = []
    B = max_x + 1
    for idx in range(B ** n):
        coords = [(idx // (B ** i)) % B for i in range(n)]
        k1 = sum(coords[i] * pw[i] for i in range(n))
        k2 = 2 * k1
        if isP[k2] and not isP[k1]:
            viols.append(tuple(coords))
    return viols


def main():
    # 1. All labeled graphs on n <= 5 over {0,1}^n
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        seen = set()
        viols = 0
        for m in range(len(pairs) + 1):
            for es in combinations(pairs, m):
                c = canonical_graph(n, es)
                if c in seen:
                    continue
                seen.add(c)
                if check_doubling_box(n, es, max_x=1):
                    viols += 1
        print(f"n={n}: all {len(seen)} non-iso graphs checked on {{0,1}}^{n} -> violations={viols}")
        assert viols == 0

    # 2. All 34 non-iso 5-vertex graphs on {0,1,2}^5 -> {0,2,4}^5
    pairs5 = list(combinations(range(5), 2))
    seen5 = set()
    viols5_2 = 0
    for m in range(len(pairs5) + 1):
        for es in combinations(pairs5, m):
            c = canonical_graph(5, es)
            if c in seen5:
                continue
            seen5.add(c)
            if check_doubling_box(5, es, max_x=2):
                viols5_2 += 1
    print(f"n=5: all {len(seen5)} non-iso graphs checked on {{0,1,2}}^5 -> violations={viols5_2}")
    assert viols5_2 == 0

    # 3. All 6-vertex graphs (connected AND disconnected) with m = 0..8 edges on {0,1}^6
    pairs6 = list(combinations(range(6), 2))
    for m in range(0, 9):
        seen6 = set()
        conn_cnt = disc_cnt = 0
        cex = []
        for es in combinations(pairs6, m):
            c = canonical_graph(6, es)
            if c in seen6:
                continue
            seen6.add(c)
            conn = is_connected(6, es)
            if conn:
                conn_cnt += 1
            else:
                disc_cnt += 1
            v = check_doubling_box(6, es, max_x=1)
            if v:
                degs = sorted(sum(1 for e in es if i in e) for i in range(6))
                cex.append((conn, es, degs, v))
        print(f"n=6, m={m}: non-iso={len(seen6):2d} (conn={conn_cnt:2d}, disc={disc_cnt:2d}) -> cex={len(cex)}")
        if m <= 7:
            assert len(cex) == 0
        else:
            assert len(cex) == 2 and all(item[0] for item in cex)
            for conn, es, degs, v in cex:
                print(f"  WITNESS (conn={conn}, degs={degs}): edges={es}, viols={v}")


if __name__ == "__main__":
    main()
