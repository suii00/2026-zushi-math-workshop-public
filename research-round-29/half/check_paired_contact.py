"""One-hole and two-hole play at a leaf, including disconnected interiors."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
from check_rank_three_small import canonical  # Only graph isomorphism.


def interiors(limit):
    old = [[]]
    for n in range(1, limit + 1):
        new = {}
        for edges in old:
            for mask in range(1 << (n-1)):
                grown = edges + [(i, n-1) for i in range(n-1) if mask >> i & 1]
                new[canonical(n, grown)] = grown
        old = list(new.values())
        for edges in old:
            yield n, edges


def graph(n, edges, contacts):
    y, x = 1 << n, 2 << n
    H = y - 1
    G = H | x | y
    adj = {1 << i: set() for i in range(n + 2)}
    for i, j in edges:
        adj[1 << i].add(1 << j)
        adj[1 << j].add(1 << i)
    for a in adj:
        if a & (y | contacts):
            adj[a].add(x)
            adj[x].add(a)

    def parts(board):
        while board:
            reached = board & -board
            while True:
                added = 0
                for v in adj:
                    if v & reached:
                        added |= sum(adj[v]) & board & ~reached
                if not added:
                    break
                reached |= added
            yield reached
            board ^= reached

    @cache
    def jumps(board):
        return [(a | b, c) for b in adj if b & board
                for a, c in permutations(adj[b], 2) if a & board and c & board]

    @cache
    def f(board, holes):
        best = -1
        for remove, fill in jumps(board):
            if fill & holes and not remove & holes:
                best = max(best, f(board, holes ^ fill ^ remove))
        return best if best >= 0 else (board ^ holes).bit_count()

    def alpha(board):
        options = {0}
        for v in adj:
            if board & v:
                options.update([s | v for s in options if not s & sum(adj[v])])
        return max(s.bit_count() for s in options)

    return y, x, H, G, adj, parts, f, alpha


def check(n, edges, contacts, counts):
    y, x, H, G, adj, parts, f, alpha = graph(n, edges, contacts)
    if len(list(parts(G))) != 1:
        return
    counts["cases"] += 1
    counts["disconnected"] += int(len(list(parts(H))) > 1)
    aH = alpha(H)
    assert alpha(G) == aH + 1
    if aH % 2:
        return
    counts["odd"] += 1
    h = aH // 2
    single, double = f(G, y), f(G, y | x)
    assert single + double >= 2*h + 1
    if single > h + 1 or double > h:
        return
    counts["tight"] += 1
    assert len(list(parts(H))) == 1 and alpha(G ^ y) == 2*h
    T = adj[x] - {y}
    for a in T:
        E = H ^ a
        assert len(list(parts(E))) == 1 and alpha(E) == 2*h - 1
        assert f(H, a) == h
        assert not adj[a] & T
        for b in adj[a] - {x}:
            assert f(H, a | b) == h
            if T == {a}:
                assert f(E, b) == h - 1
            for t in T - {a}:
                assert f(H, a | b | t) <= h - 1
                assert f(E, b) == h and f(E, b | t) == h - 1
    print("tight", n, edges, sorted(a.bit_length()-1 for a in T))


def triples(counts):
    # Rooted K2, two rootings of P3, K3 and C4. The common point is vertex 0.
    arms = [
        [(0, 1)],
        [(0, 1), (1, 2)],
        [(0, 1), (0, 2)],
        [(0, 1), (1, 2), (0, 2)],
        [(0, 1), (1, 2), (2, 3), (0, 3)],
    ]
    for triple in combinations_with_replacement(arms, 3):
        n, edges, layout = 1, [], []
        for arm in triple:
            m = max(max(edge) for edge in arm) + 1
            edges.append((0, n))
            edges.extend((n+i, n+j) for i, j in arm)
            layout.append((((1 << m)-1) << n, 1 << n, 2 << n))
            n += m
        for contacts in [1, 1 | layout[0][1], 1 | layout[0][2]]:
            y, x, H, G, adj, parts, f, alpha = graph(n, edges, contacts)
            lower = f(G, y | x) - int(contacts == 1)
            for i, j, k in permutations(layout):
                ui = f(i[0], i[1])
                uj = f(j[0], j[1])
                vk = f(k[0], k[2])
                wj = f(j[0], j[1] | j[2])
                wk = f(k[0], k[1] | k[2])
                assert lower >= max(ui + uj + vk, ui + wj + wk)
                counts["ordered"] += 1


if __name__ == "__main__":
    stats = Counter()
    for size, graph_edges in interiors(6):
        stats["interiors"] += 1
        for T in range(1, 1 << size):
            check(size, graph_edges, T, stats)
    triples(stats)
    print(dict(sorted(stats.items())))
