"""Bridges.md. Direct searches without the interface table or its truncations."""

from functools import cache
from itertools import combinations

from check_triple import bits


def graph(n, edges):
    full = (1 << n) - 1
    adj = {v: 0 for v in bits(full)}
    for i, j in edges:
        a, b = 1 << i, 1 << j
        adj[a] |= b
        adj[b] |= a

    def parts(s):
        while s:
            t = s & -s
            while True:
                old = t
                for v in bits(t):
                    t |= adj[v] & s
                if t == old:
                    break
            yield t
            s -= t

    @cache
    def alpha(s):
        if not s:
            return 0
        p = s & -s
        return max(alpha(s-p), 1 + alpha((s-p) & ~adj[p]))

    @cache
    def play(s, word="", empty=False):
        # Interface actions at bit 1, interleaved with jumps in any order.
        best = -100
        if word:
            c = word[0]
            if c == "C" and not s & 1 or c == "D" and s & 1:
                best = play(s ^ 1, word[1:], empty)
            if c in "UL" and s & 1:
                for a in bits(adj[1] & (s if c == "U" else ~s)):
                    best = max(best, play(s ^ 1 ^ a, word[1:], empty))
        elif not (empty and s & 1) and all(not adj[v] & s for v in bits(s)):
            return s.bit_count()
        for b in bits(s):
            for a in bits(adj[b] & s):
                for c in bits(adj[b] & ~s):
                    best = max(best, play(s ^ a ^ b ^ c, word, empty))
        return best

    return full, adj, parts, alpha, play


def atoms(n):
    counts = [0]*3
    pairs = list(combinations(range(n), 2))
    for m in range(1 << len(pairs)):
        edges = [pairs[a.bit_length()-1] for a in bits(m)]
        full, _, parts, alpha, play = graph(n, edges)
        if next(parts(full)) != full:
            continue
        h, b = alpha(full), alpha(full-1)
        k = sum(t.bit_count() > 1 for t in parts(full-1))
        counts[min(2, k)] += 1

        def check(words, target, empty):
            values = [play(full, w, empty) for w in words]
            assert 2*min(values) >= target-1
            assert all(a+c >= target for a, c in combinations(values, 2))

        check(("D", "U", "UC"), h, False)
        if k == 1:
            check(("U", "DD", "DL"), b, True)
        if k >= 2:
            assert 2*min(play(full, w, True) for w in ("D", "UL")) >= b
    print("atoms", n, *counts)


def examples():
    # A path or a branching tree. A triangle shares one vertex with the tree.
    # Two stars of order three are attached at two tree leaves.
    for tree in [[(0, 1), (1, 2), (2, 3), (3, 4)],
                 [(0, 1), (1, 2), (1, 3), (3, 4)]]:
        margins = []
        for p in range(5):
            for u, v in combinations(range(5), 2):
                if any(sum(i in e for e in tree) != 1 for i in (u, v)):
                    continue
                edges = tree + [(p, 5), (5, 6), (6, p), (u, 7), (7, 8), (7, 9),
                                (v, 10), (10, 11), (10, 12)]
                full, adj, _, alpha, play = graph(13, edges)
                for x in bits(full - (1 << 5) - (1 << 6)):
                    value = play(full-x) + max(play(full-x-y) for y in bits(adj[x]))
                    margins.append(value - (alpha(full)+2-1))
        assert min(margins) >= 0
        print("bridges", len(margins), min(margins), margins.count(0))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    for size in range(2, 7):
        atoms(size)
    examples()
