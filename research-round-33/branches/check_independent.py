"""Independent.md. Direct checks for multiple holes and leaf roots."""

from functools import cache
from itertools import combinations

from check_triple import bits, roots


def check(n, edges, row):
    full = (1 << n) - 1
    adj = {a: 0 for a in bits(full)}
    for i, j in edges:
        a, b = 1 << i, 1 << j
        adj[a] |= b
        adj[b] |= a
    seen = 1
    for _ in range(n-1):
        for a in bits(seen):
            seen |= adj[a]
    if seen != full:
        return
    row[0] += 1

    def independent(s):
        return all(not (adj[a] & s) for a in bits(s))

    @cache
    def alpha(s):
        if not s:
            return 0
        v = s & -s
        return max(alpha(s-v), 1 + alpha(s & ~v & ~adj[v]))

    def match(left, right):
        if not left:
            return True
        v = left & -left
        return any(match(left-v, right-w) for w in bits(adj[v] & right))

    @cache
    def play(s):
        if independent(s):
            return s.bit_count()
        return max(play(s ^ a ^ b ^ c) for b in bits(s)
                   for a in bits(adj[b] & s) for c in bits(adj[b] & ~s))

    h = alpha(full)
    matched = False
    if 2*h <= n:
        for subset in combinations(bits(full), h):
            s = sum(subset)
            if independent(s) and match(s, full-s):
                matched = True
                break
    mandatory = sum(a for a in bits(full) if alpha(full-a) < h)
    leaves = sum(a for a in bits(full) if adj[a].bit_count() == 1)
    if matched and mandatory & leaves & 1:
        row[1] += 1
        assert 2*play(full-1) >= h+1
    rest = full & ~1
    s = rest
    while s:
        holes = s | 1
        k = holes.bit_count()
        if k <= h+1:
            twice = sum((adj[v] & holes).bit_count() for v in bits(holes))
            case = None
            if not twice and holes & ~mandatory:
                case = 2
            elif k >= 3 and twice == 2:
                case = 3
            elif k >= 3 and matched:
                case = 4 if twice else 5 if holes & leaves else 6
            if case is not None:
                row[case] += 1
                if 2*play(full-holes) < h-k+2:
                    # No theorem assumed in the last category.
                    assert case == 6
                    row[7] += 1
        s = (s-1) & rest


def main():
    for n in range(2, 7):
        row = [0]*8
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [pairs[t.bit_length()-1] for t in bits(code)]
            check(n, edges, row)
        print("graph", n, *row)
    counts = [[0]*8 for _ in range(12)]
    for n, edges in roots(len(counts)-1):
        if n >= 2:
            check(n, edges, counts[n])
    for n in range(2, len(counts)):
        print("tree", n, *counts[n])
    # Special cases with even independence number and a mandatory leaf 0.
    split = [(0, 1), (1, 2), (1, 3)]
    split.extend(combinations(range(5, 8), 2))
    split.extend((i, j) for i in range(2, 5) for j in range(5, 8))
    for n, edges in [
        (8, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 2),
             (1, 6), (1, 7), (6, 7)]),
        (8, split),
        (12, split + [(1, 8), (8, 9), (1, 10), (10, 11)]),
    ]:
        row = [0]*8
        check(n, edges, row)
        assert row[1] == 1
        print("example", n, *row)
    # Independent mandatory holes, no leaves, with a matched maximum set.
    for k in (3, 4, 5):
        row = [0]*8
        edges = list(combinations(range(k, 2*k), 2))
        edges.extend((i, j) for i in range(k) for j in range(k, 2*k))
        check(2*k, edges, row)
        print("split", 2*k, *row)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    main()
