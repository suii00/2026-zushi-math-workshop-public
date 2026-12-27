"""Check the four-row table and the two starting conventions in the short paper."""

from itertools import permutations


def pegs(*vertices):
    return frozenset(vertices)


def jumps(edges):
    """All oriented paths of length two, including paths inside a triangle."""
    neighbors = {}
    for a, b in edges:
        neighbors.setdefault(a, set()).add(b)
        neighbors.setdefault(b, set()).add(a)
    return [(a, b, c) for b, ends in neighbors.items()
            for a, c in permutations(ends, 2)]


def successors(paths, board):
    return {board ^ {a, b, c} for a, b, c in paths
            if a in board and b in board and c not in board}


def terminal_counts(paths, starts):
    pending = set(starts)
    seen = set()
    counts = set()
    while pending:
        board = pending.pop()
        seen.add(board)
        after = successors(paths, board)
        if not after:
            counts.add(len(board))
        pending.update(after - seen)
    return counts


def check_workshop_position():
    """Problem 13, workshop AI note (14 Nov 2026): two cover vertices can cost five jumps."""
    edges = [(0, 1), (0, 2), (0, 3), (1, 4), (5, 6), (5, 7),
             (5, 8), (6, 9), (1, 10), (10, 11), (11, 6)]
    board = pegs(0, 2, 3, 4, 5, 7, 8, 9)
    # The occupied edges are covered by 0,5 and include a matching of size two.
    assert {(a, b) for a, b in edges if a in board and b in board} == {
        (0, 2), (0, 3), (5, 7), (5, 8)}
    # Leaf 2 has no vacant neighbor, so the OpenAt hypothesis fails.
    assert terminal_counts(jumps(edges), [board]) == {2, 3}


def check(n):
    leaves = {7} | set(range(9, n))
    tree = [(0, 1), (1, 2), (2, 3), (3, 4), (1, 8)]
    tree.extend((0, v) for v in leaves | {5, 6})
    h = jumps(tree)
    g = jumps(tree + [(5, 6)])

    # Reverse play starts with pegs (not holes) on C. Compare entire rows,
    # including all extra landing vertices, before looking at the counts.
    start = pegs(0, 1, 3, 5)
    rows = {pegs(1, 3, w): set() for w in leaves | {6}}
    rows.update({pegs(3, 5, w): set() for w in leaves | {8}})
    rows[pegs(2, 3, 5)] = {pegs(1, 5), pegs(4, 5)}
    rows[pegs(3, 5, 6)] = {pegs(0, 3)}
    assert successors(g, start) == rows.keys()
    for board, after in rows.items():
        assert successors(g, board) == after
        assert all(not successors(g, pair) for pair in after)
    reverse = terminal_counts(g, [start])
    assert reverse == {2, 3}

    # Ordinary play starts with one hole. Keep every reachable position.
    full = frozenset(range(n))
    starts = [full - {v} for v in full]
    before = terminal_counts(g, starts)
    after = terminal_counts(h, starts)
    assert (max(before), max(after)) == (n - 5, n - 3)
    if n == 9:
        # Restoring edge 56 at the displayed H finish allows a choice of lengths.
        restored = full - {0, 1, 3}
        assert not successors(h, restored)
        assert {len(restored) - k for k in terminal_counts(g, [restored])} == {2, 3, 4}

        board = full - {0}
        for a, b, c in [(8, 1, 0), (5, 0, 1), (2, 1, 0), (6, 0, 1),
                        (4, 3, 2), (2, 1, 0), (7, 0, 1)]:
            assert (a, b, c) in g and a in board and b in board and c not in board
            board = board ^ {a, b, c}
        assert board == pegs(1)
    print(n, max(before), max(after), sorted(reverse))


if __name__ == "__main__":
    check_workshop_position()
    for size in range(9, 16):
        check(size)
