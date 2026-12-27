"""Independent full-board checks for ForkLocal.md. No root operations."""
from functools import lru_cache
from itertools import combinations


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def ancilla(old, t, p, q):
    adj = [a.copy() for a in old]
    for length, parent in ((t, 0), (p, len(old)+t-1 if t else 0),
                           (q, len(old)+t-1 if t else 0)):
        for _ in range(length):
            adj[parent].add(len(adj))
            adj.append({parent})
            parent = len(adj)-1
    return adj


def alpha(adj):
    @lru_cache(None)
    def count(vertices):
        if not vertices:
            return 0
        i = max(vertices, key=lambda v: len(adj[v] & vertices))
        rest = vertices - {i}
        return max(count(rest), 1 + count(rest - adj[i]))

    return count(frozenset(range(len(adj))))


def play(adj, start):
    layer = {frozenset(start)}
    for n in range(len(adj)+1):
        after = set()
        for pegs in layer:
            terminal = True
            for y in pegs:
                for x in pegs & adj[y]:
                    terminal = False
                    for z in adj[y] - pegs:
                        after.add((pegs - {x, y}) | {z})
            if terminal:
                return n
        layer = after
    raise ValueError("No independent finish")


def examples():
    complete = graph(6, [(i, j) for i in range(3) for j in range(3, 6)])
    for old, pegs, shape, target in (
        (complete, {3, 4, 5}, (0, 1, 4), 5),
        (complete, {0, 1, 2}, (0, 1, 1), 13),
        (complete, {3, 4, 5}, (6, 1, 4), 9),
        (complete, {0, 1, 2}, (2, 1, 1), 11),
        (graph(2, [(0, 1)]), {1}, (0, 1, 6), 8),
        (graph(3, [(0, 1), (0, 2)]), {1, 2}, (8, 1, 4), 12),
        (graph(4, [(0, 1), (1, 2), (1, 3)]), {0, 2, 3}, (7, 1, 4), 13),
    ):
        adj = ancilla(old, *shape)
        h = play(adj, pegs | set(range(len(old), len(adj))))
        gain = alpha(adj)-alpha(old)
        k = sum(shape)
        assert 5 * (h + gain - k) - k == target
        print(len(old), int(0 in pegs), shape, h, gain, target)


def small():
    checks = 0
    for n in range(2, 5):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            old = graph(n, [e for i, e in enumerate(pairs) if mask >> i & 1])
            seen = {0}
            for _ in range(n-1):
                seen = seen.union(*(old[i] for i in seen))
            if len(seen) < n:
                continue
            placements = []
            for subset in range(1 << n):
                pegs = {i for i in range(n) if subset >> i & 1}
                if all(not pegs & old[i] for i in pegs):
                    placements.append(pegs)
            basic = min(map(len, old)) >= 2
            for k in range(2, 8):
                for t in range(k-1):
                    for p in range(1, (k-t)//2 + 1):
                        adj = ancilla(old, t, p, k-t-p)
                        gain = alpha(adj)-alpha(old)
                        for pegs in placements:
                            h = play(adj, pegs | set(range(n, n+k)))
                            if t:
                                bound = (11 if basic else 13) if 0 in pegs else (9 if basic else 12)
                            else:
                                bound = (13 if k == 2 else 7) if 0 in pegs else (5 if basic else 8)
                            assert 5 * (h + gain - k) - k <= bound
                            checks += 1
    print("small", checks)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    examples()
    small()
