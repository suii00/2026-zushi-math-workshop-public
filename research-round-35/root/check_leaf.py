"""Leaf.md. Work with actual positions and all the jumps of the graph."""
from functools import cache
from heapq import heappop, heappush
from itertools import combinations


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def pieces(adj, unseen):
    while unseen:
        start = unseen & -unseen
        todo = start
        part = 0
        while todo:
            u = todo & -todo
            unseen ^= u
            part |= u
            todo = (todo | adj[u]) & unseen
        yield part


def solve(adj, board, root, need_cost):
    n = board.bit_count()
    vertices = list(bits(board))
    assert n >= 2 and root in vertices
    moves = [(p | q, r) for q in vertices for p in bits(adj[q] & board)
             for r in bits(adj[q] & board & ~p)]
    independent = set()
    mask = board
    best = gap = 0
    kernel = board
    while True:
        neighbors = 0
        for p in bits(mask):
            neighbors |= adj[p] & board
        if not neighbors & mask:
            independent.add(mask)
            best = max(best, mask.bit_count())
            g = mask.bit_count() - neighbors.bit_count()
            if g > gap:
                gap, kernel = g, board
            if g == gap:
                kernel &= mask
        if not mask:
            break
        mask = (mask - 1) & board

    # No root operation once the one or two holes have been specified.
    @cache
    def finish(mask):
        if mask in independent:
            return mask.bit_count()
        return max((finish((mask ^ out) | put) for out, put in moves
                    if mask & out == out and not mask & put), default=-1)

    f = finish(board ^ root)
    m = max(finish(board ^ root ^ v) for v in bits(adj[root] & board))
    assert min(f, m) >= 0
    z = 2 * best - 1 - f - m
    tau = n - best
    assert z <= tau
    if not need_cost:
        return best, tau, tau - z, f, m, kernel

    # All moves including refills. Do not assume an optimal initial word.
    heap, visited = [(0, board)], set()
    extra = [(root, 0)] + [op for v in bits(adj[root] & board)
                           for op in ((root | v, 0), (root, v))]
    while heap:
        cost, s = heappop(heap)
        if s in visited:
            continue
        if s in independent:
            d = cost - tau
            assert 2 * d <= z
            return best, tau, tau - z, f, m, d
        visited.add(s)
        if not s & root:
            heappush(heap, (cost, s | root))
        for out, put in moves + extra:
            if s & out == out and not s & put:
                heappush(heap, (cost + 1, (s ^ out) | put))
    raise AssertionError("no solution")


def inspect(n, edges):
    adj = {1 << i: 0 for i in range(n)}
    for u, v in edges:
        adj[1 << u] |= 1 << v
        adj[1 << v] |= 1 << u
    board = (1 << n) - 1
    assert adj[1] == 2
    if next(pieces(adj, board)) != board:
        return (0,) * 7
    alpha, tau, slack, f, m, d = solve(adj, board, 1, True)
    groups = list(pieces(adj, board ^ 3))
    active = [c for c in groups if c.bit_count() > 1]
    s = len(groups) - len(active)
    size = 1 + s
    contacts = gain = ties = 0
    for c in active:
        neighbors = adj[2] & c
        assert neighbors
        for p in bits(neighbors):
            a, b, h, u, v, kernel = solve(adj, c, p, False)
            assert slack >= h
            contacts += 1
            gain += h > 0
            ties += h == slack
            if 2 * d == tau:
                assert h == 0 and 0 <= u - v <= 2
                if not kernel & p:
                    assert b % 2 == 0 and u - v == 1
            if len(active) == 1:
                assert f >= 1 + s + u and m >= s + v
                assert d <= a - max(u, v)
                if 2 * d == tau:
                    assert u == v == a - d and kernel & p
        size += a
    assert size == alpha
    if len(active) == 2:
        assert 2 * d < tau
    if not active:
        assert not d
    return 1, contacts, gain, ties, slack == 0, 2 * d == tau, len(active) == 2


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    for n in range(2, 8):
        pairs = list(combinations(range(1, n), 2))
        cases = (inspect(n, [(0, 1)] + [e for j, e in enumerate(pairs) if mask >> j & 1])
                 for mask in range(1 << len(pairs)) if mask.bit_count() >= n - 2)
        print(n, *map(sum, zip(*cases)), flush=True)
    # A leaf attached to a four-cycle. Both contacts in the one component.
    c4 = inspect(5, [(0, 1), (1, 2), (1, 4), (2, 3), (3, 4)])
    assert c4[1] == 2 and c4[5]
    print("cycle", *c4)
    for k in (2, 3, 4):
        edges = [(0, 1)]
        for j in range(k):
            p = 2 + 3 * j
            edges.extend([(1, p), (p, p + 1), (p + 1, p + 2)])
        row = inspect(2 + 3 * k, edges)
        assert row[4] and row[5] == (k == 3)
        print("paths", k, *row)


if __name__ == "__main__":
    main()
