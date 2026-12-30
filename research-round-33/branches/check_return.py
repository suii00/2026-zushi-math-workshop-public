"""Return.md. Verify the branch alternative directly on graphs and rooted trees."""

from functools import cache
from itertools import combinations

from check_triple import bits, roots


def inspect(n, edges, counts):
    full = (1 << n) - 1
    u, y = 1, 1 << n
    adj = {v: 0 for v in bits(full | y)}
    for i, j in edges:
        a, b = 1 << i, 1 << j
        adj[a] |= b
        adj[b] |= a
    reach = u
    for _ in range(n - 1):
        for v in bits(reach):
            reach |= adj[v]
    if reach != full:
        return
    counts[0] += 1

    @cache
    def alpha(s):
        if not s:
            return 0
        p = s & -s
        return max(alpha(s-p), 1 + alpha((s-p) & ~adj[p]))

    @cache
    def play(s, extended=False):
        if not any(adj[b] & s for b in bits(s)):
            return -1 if extended and s & (u | y) else s.bit_count()
        return max(play(s ^ a ^ b ^ c, extended)
                   for b in bits(s) for a in bits(adj[b] & s)
                   for c in bits(adj[b] & ~s))

    def on_cycle(v):
        others = adj[v]
        if others.bit_count() < 2:
            return False
        for a in bits(others):
            reached = a
            for _ in range(n - 2):
                for w in bits(reached):
                    reached |= adj[w] & ~v
            if reached & (others-a):
                return True
        return False

    h = alpha(full)
    mandatory = alpha(full-u) < h
    counts[1] += mandatory
    scores = {v: play(full-u) + play(full-v) for v in bits(adj[u])}
    leaves = {v for v in bits(full) if adj[v].bit_count() == 1}
    assert all(s > h for v, s in scores.items() if u in leaves or v in leaves)
    score = max(scores.values())
    assert score >= h
    if score == h:
        counts[2] += 1
        counts[3] += mandatory
        assert h % 2 == 0
        assert any(on_cycle(v) and not adj[v] & sum(leaves) for v in bits(full))
        adj[u] |= y
        adj[y] = u
        assert 2*play(full, True) >= h


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    for n in range(2, 7):
        free = list(combinations(range(n), 2))
        counts = [0]*4
        for mask in range(1 << len(free)):
            inspect(n, [free[t.bit_length()-1] for t in bits(mask)], counts)
        print("graph", n, *counts)
    rows = [[0]*4 for _ in range(14)]
    for n, edges in roots(len(rows)-1):
        if n >= 2:
            inspect(n, edges, rows[n])
    for n in range(2, len(rows)):
        print("tree", n, *rows[n])
