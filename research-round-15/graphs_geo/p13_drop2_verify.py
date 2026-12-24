"""Problem 13 (Round 12): Fool's Solitaire single-edge deletion DROP = 2 infinite family
G_{p,q,r} = T_{p,q,r} + (1,2) (p,q,r >= 2, n = p+q+r+4):
  - alpha(G_{p,q,r}) = alpha(T_{p,q,r}) = p + q + r + 1
  - F(G_{p,q,r}) = p + q + r + 1 (explicit 2-jump terminal play from hole at 1)
  - F(T_{p,q,r}) = p + q + r - 1 (bipartite jump-parity >= 4 jumps lower bound + explicit 4-jump play;
    note T_{p,q,r} is a diameter-4 tree of the Beeler-Walvoort 2015 class)
  - Single-edge deletion DROP = F(G) - F(G - e) = 2 (alpha unchanged), outside Loeb-Wise joins,
    with exact non-isomorphic count floor((n - 8)^2 / 4) for n >= 10.
Also checks Loeb-Wise join K_{2,b} + e (DROP = 1)."""


def fools_solitaire_exact(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    jumps = []
    for y in range(n):
        nbrs = list(adj[y])
        for x in nbrs:
            for z in nbrs:
                if x != z:
                    jumps.append((1 << x, 1 << y, 1 << z, (1 << x) | (1 << y) | (1 << z)))
    memo = {}

    def dfs(mask):
        if mask in memo:
            return memo[mask]
        best = -1
        for bx, by, bz, flip in jumps:
            if (mask & bx) and (mask & by) and not (mask & bz):
                val = dfs(mask ^ flip)
                if val > best:
                    best = val
        if best == -1:
            best = mask.bit_count()
        memo[mask] = best
        return best

    full = (1 << n) - 1
    return max(dfs(full ^ (1 << h)) for h in range(n))


def main():
    # 1. Exact bitmask DP verification for all 2 <= p <= q <= r <= 4 with n <= 14
    for p in range(2, 5):
        for q in range(p, 5):
            for r in range(q, 5):
                n = 4 + p + q + r
                if n > 14:
                    continue
                edges_T = [(0, 1), (0, 2), (0, 3)]
                idx = 4
                for _ in range(p):
                    edges_T.append((1, idx)); idx += 1
                for _ in range(q):
                    edges_T.append((2, idx)); idx += 1
                for _ in range(r):
                    edges_T.append((3, idx)); idx += 1
                FT = fools_solitaire_exact(n, edges_T)
                FG = fools_solitaire_exact(n, edges_T + [(1, 2)])
                assert FT == p + q + r - 1 and FG == p + q + r + 1
                print(f"  Exact DP (p,q,r)=({p},{q},{r}) n={n:2d}: F(T)={FT}, F(G)={FG}, DROP={FG-FT}")

    # 2. Explicit 2-jump (G) and 4-jump (T) terminal play verification for ALL 2 <= p,q,r <= 6
    for p in range(2, 7):
        for q in range(2, 7):
            for r in range(2, 7):
                n = 4 + p + q + r
                edges = [(0, 1), (0, 2), (0, 3)]
                l1 = list(range(4, 4 + p))
                l2 = list(range(4 + p, 4 + p + q))
                l3 = list(range(4 + p + q, n))
                for x in l1: edges.append((1, x))
                for x in l2: edges.append((2, x))
                for x in l3: edges.append((3, x))
                adj = {i: set() for i in range(n)}
                for u, v in edges:
                    adj[u].add(v); adj[v].add(u)

                def check_play(extra, hole, moves):
                    a2 = {k: set(v) for k, v in adj.items()}
                    for u, v in extra:
                        a2[u].add(v); a2[v].add(u)
                    pegs = set(range(n)) - {hole}
                    for x, y, z in moves:
                        assert x in pegs and y in pegs and z not in pegs
                        assert y in a2[x] and z in a2[y] and x != z
                        pegs.remove(x); pegs.remove(y); pegs.add(z)
                    for y in pegs:
                        for x in a2[y]:
                            if x in pegs:
                                for z in a2[y]:
                                    assert not (z != x and z not in pegs)
                    return len(pegs)

                assert check_play([], l1[0], [(0, 1, l1[0]), (l2[0], 2, 0), (3, 0, 1), (l1[1], 1, 0)]) == p + q + r - 1
                assert check_play([(1, 2)], 1, [(3, 0, 1), (2, 1, 0)]) == p + q + r + 1
    print("Explicit 4-jump (T) and 2-jump (G) terminal plays verified for all 125 tuples 2<=p,q,r<=6.")

    # 3. Verify exact non-isomorphic count formula floor((n-8)^2 / 4) for n = 10..40
    for n in range(10, 41):
        cnt = sum(1 for r in range(2, n - 7) for p in range(2, n - 3) for q in range(p, n - 3) if p + q + r == n - 4)
        assert cnt == ((n - 8) ** 2) // 4
    print("Exact non-isomorphic family count floor((n-8)^2/4) verified for n=10..40.")

    # 4. Loeb-Wise K_{2,b} + e check (b = 3..7): DROP = 1
    for b in range(3, 8):
        n = 2 + b
        e_bip = [(0, 2 + i) for i in range(b)] + [(1, 2 + i) for i in range(b)]
        f0 = fools_solitaire_exact(n, e_bip)
        f1 = fools_solitaire_exact(n, e_bip + [(0, 1)])
        assert f0 == b - 1 and f1 == b
    print("Loeb-Wise K_{2,b}+e (b=3..7): F(K_{2,b})=b-1, F(K_{2,b}+e)=b (DROP=1) verified.")


if __name__ == "__main__":
    main()
