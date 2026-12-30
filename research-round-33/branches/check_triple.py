"""Triple.md. Check hole triples in labelled graphs and trees rooted at b."""

from functools import cache
from itertools import combinations


def bits(s):
    while s:
        v = s & -s
        s -= v
        yield v


def roots(limit):
    # Canonical multiset of rooted subtrees, represented by sorted indices.
    children, sizes = [], []

    def extend(rem, start, row):
        if rem == 0:
            yield row
            return
        for j in range(start, len(sizes)):
            if sizes[j] > rem:
                break
            yield from extend(rem - sizes[j], j, row + (j,))

    def add(tree, parent):
        v = len(edges) + 1
        edges.append((parent, v))
        for branch in children[tree]:
            add(branch, v)

    for n in range(1, limit + 1):
        for branches in extend(n - 1, 0, ()):
            children.append(branches)
            sizes.append(n)
            edges = []
            for tree in branches:
                add(tree, 0)
            assert len(edges) == n - 1
            yield n, edges


def inspect(n, edges, counts, tree):
    allv = (1 << n) - 1
    g = {v: 0 for v in bits(allv)}
    for i, j in edges:
        a, b = 1 << i, 1 << j
        g[a] |= b
        g[b] |= a
    reach = 1
    for _ in range(n - 1):
        for v in bits(reach):
            reach |= g[v]
    if reach != allv:
        return
    counts[0] += 1

    @cache
    def alpha(s):
        if not s:
            return 0
        a = s & -s
        return max(alpha(s - a), 1 + alpha((s - a) & ~g[a]))

    @cache
    def play(board, s):
        if not any(g[v] & s for v in bits(s)):
            return s.bit_count()
        return max(play(board, s ^ v ^ p ^ w)
                   for v in bits(s) for p in bits(g[v] & s)
                   for w in bits(g[v] & board & ~s))

    h = alpha(allv)
    if h % 2:
        return
    b = 1
    pairs = combinations(bits(g[b]), 2) if tree else [(2, 4)]
    for a, c in pairs:
        if not (g[c] & ~(a | b)):
            a, c = c, a
        if not (g[c] & ~(a | b)):
            continue
        counts[1] += 1
        f = play(allv, allv ^ a ^ b ^ c)
        if 2*f >= h:
            continue
        counts[2] += 1
        counts[3] += h > 4
        assert 2*f == h - 2
        v, = bits(g[c] ^ b)
        w, = bits(g[v] & ~(a | c))
        assert g[a] in (b, b | v) and g[w] == v
        assert g[v] in (c | w, a | c | w)
        assert all(alpha(allv - z) == h - 1 for z in (a, c, w))
        B = allv ^ a ^ b ^ c ^ v ^ w
        assert B.bit_count() >= 2 and g[b] & B
        reach = B & -B
        for _ in range(B.bit_count() - 1):
            for q in bits(reach):
                reach |= g[q] & B
        assert reach == B
        assert alpha(B) == h - 3
        for u in bits(g[b] & B):
            for p in bits(g[u] & B):
                assert 2*play(B, B ^ u ^ p) == h - 4
                assert 2*play(B, B ^ p) == h - 2


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for n in range(4, 8):
        # Vertex order b,a,c,z. All edges except the specified path are free.
        fixed = [(0, 1), (0, 2), (2, 3)]
        free = [e for e in combinations(range(n), 2) if e not in fixed]
        counts = [0]*4
        for mask in range(1 << len(free)):
            edges = fixed + [free[t.bit_length()-1] for t in bits(mask)]
            inspect(n, edges, counts, False)
        print("graph", n, *counts)
    rows = [[0]*4 for _ in range(14)]
    for n, edges in roots(len(rows) - 1):
        if n >= 4:
            inspect(n, edges, rows[n], True)
    for n in range(4, len(rows)):
        print("tree", n, *rows[n])
