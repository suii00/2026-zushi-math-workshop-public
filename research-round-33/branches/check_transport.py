"""Transport.md. Direct play, critical sets and the two cut lemmas."""

from functools import cache
from itertools import combinations

from check_triple import bits, roots


def check(n, edges, row):
    full = (1 << n) - 1
    adj = {v: 0 for v in bits(full)}
    for i, j in edges:
        v, w = 1 << i, 1 << j
        adj[v] |= w
        adj[w] |= v

    @cache
    def neighbors(s):
        if not s:
            return 0
        v = s & -s
        return adj[v] | neighbors(s-v)

    def components(s):
        while s:
            part = s & -s
            while more := neighbors(part) & s & ~part:
                part |= more
            s -= part
            yield part

    if next(components(full)) != full:
        return
    row[0] += 1

    @cache
    def alpha(s):
        if not s:
            return 0
        v = s & -s
        return max(alpha(s-v), 1 + alpha(s & ~v & ~adj[v]))

    @cache
    def match(s, board):
        if not s:
            return True
        v = s & -s
        return any(match(s-v, board-w) for w in bits(adj[v] & board))

    @cache
    def play(board, s):
        if not (neighbors(s) & s):
            return s.bit_count()
        return max(play(board, s ^ a ^ b ^ c)
                   for b in bits(s) for a in bits(s & adj[b])
                   for c in bits(board & ~s & adj[b]))

    @cache
    def kernel(board):
        best, common = 0, 0
        s = board
        while s:
            if not (neighbors(s) & s):
                diff = s.bit_count() - (neighbors(s) & board).bit_count()
                if diff > best:
                    best, common = diff, s
                elif diff == best:
                    common &= s
            s = (s-1) & board
        return common

    h = alpha(full)
    core = kernel(full)
    outside = full & ~core & ~neighbors(core)
    required = sum(v for v in bits(full) if alpha(full-v) < h)
    assert core & ~required == 0
    for b in bits(required):
        for part in components(full-b):
            assert kernel(part) & ~core == 0
    row[1] += not core

    def bad_triple(X):
        assert X & ~required == 0 and not (neighbors(X) & X)
        for x in bits(X):
            Y = X-x
            for t in bits(full-X):
                board = full-t
                occupied = adj[t] & board & ~X
                if not occupied or not match(Y, board):
                    continue
                parts = list(components(board))
                # An edge bt is a bridge exactly when b is the sole
                # contact of the component containing b after deleting t.
                for part in parts:
                    contacts = adj[t] & part
                    if part & X == x and contacts.bit_count() == 1:
                        assert not (contacts & required and occupied & ~part)
                if not (t & adj[x]):
                    continue
                if len(parts) == 1:
                    row[7] += 1
                    for v in bits(occupied):
                        holes = v | Y
                        assert not (neighbors(holes) & holes)
                        assert 2*play(board, board-holes) == alpha(board)-2
                else:
                    row[8] += 1
                    assert len(parts) == 2
                    D, A = sorted(parts, key=lambda p: not (p & x))
                    assert X & ~D == 0 and occupied & ~A == 0
                    if A.bit_count() > 1:
                        assert (adj[t] & X).bit_count() >= 2
                        for v in bits(occupied):
                            assert 2*play(A, A-v) < alpha(A)

    # The root 0 is one of the prescribed holes.
    for k in range(3, min(n, h+1)+1):
        for rest in combinations(bits(full-1), k-1):
            X = 1 + sum(rest)
            independent = not (neighbors(X) & X)
            applies = match(X & core, full) and (
                X & outside or (independent and X & ~core)
                or (not independent and k >= 4))
            case = 2 if not core else 3 if applies else 4
            row[case] += 1
            twice = 2*play(full, full-X)
            assert twice >= h-k+1
            if twice == h-k+1:
                assert not applies
                row[5] += 1
                if k == 3 and independent:
                    row[6] += 1
                    bad_triple(X)


def main():
    for n in range(3, 7):
        row = [0]*9
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [pairs[v.bit_length()-1] for v in bits(mask)]
            check(n, edges, row)
        print("graph", n, *row)
    counts = [[0]*9 for _ in range(12)]
    for n, edges in roots(len(counts)-1):
        if n >= 3:
            check(n, edges, counts[n])
    for n in range(3, len(counts)):
        print("tree", n, *counts[n])
    examples = [
        # The path example in section 8.
        (7, [(0, 1), (1, 2), (2, 3), (3, 4), (1, 5), (5, 6)]),
        # A matched split graph with four mandatory non-leaves.
        (8, list(combinations(range(4, 8), 2))
            + [(i, j) for i in range(4) for j in range(4, 8)]),
        # Two mixed cases, with a 4-cycle and a branch with a low point.
        (11, [(0, 1), (1, 2), (1, 3), (0, 4), (4, 5), (5, 6),
              (6, 7), (7, 4), (0, 8), (8, 9), (8, 10), (9, 10)]),
        (12, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (3, 5),
              (4, 5), (2, 6), (6, 7), (6, 8), (8, 9), (9, 10), (10, 11)]),
    ]
    for n, edges in examples:
        row = [0]*9
        check(n, edges, row)
        print("example", n, *row)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
