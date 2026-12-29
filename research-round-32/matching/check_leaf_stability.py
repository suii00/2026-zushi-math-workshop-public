"""LeafStability.md. Check the local minima and replay both global constructions."""

from functools import cache
from heapq import heappop, heappush
from itertools import permutations

CYCLE = [(0, 1), (0, 8), (0, 13), (1, 2), (2, 3), (3, 4), (3, 5),
         (5, 6), (6, 7), (8, 9), (9, 10), (10, 11), (10, 13), (11, 12)]
BOARDS = {
    # Order, edges, root, neighbour in the initial U, remaining ordinary jumps.
    "J": (14, CYCLE, 12, 11,
          [(9, 10, 11), (0, 8, 9), (2, 1, 0), (13, 0, 8),
           (5, 3, 2), (7, 6, 5), (9, 8, 0)]),
    "J+": (15, CYCLE + [(0, 14)], 12, 11,
           [(13, 10, 11), (14, 0, 13), (2, 1, 0), (8, 0, 14),
            (5, 3, 2), (7, 6, 5)]),
    "S": (5, [(0, 1), (1, 2), (2, 3), (3, 4), (1, 4)], 0, 1,
          [(3, 2, 1), (1, 4, 3)]),
}
AFTER_D = [(2, 1, 0), (4, 3, 2)]


def local(name):
    n, edges, root, _, steps = BOARDS[name]
    full = (1 << n) - 1
    adj = [set() for _ in range(n)]
    for v, w in edges:
        assert 0 <= v < w < n and w not in adj[v]
        adj[v].add(w)
        adj[w].add(v)
    root_bit = 1 << root
    jumps = [((1 << i) | (1 << j), 1 << k)
             for j in range(n) for i, k in permutations(adj[j], 2)]

    def moves(p):
        yield p ^ root_bit, int(bool(p & root_bit))  # D or C
        if p & root_bit:
            for i in adj[root]:
                yield p ^ root_bit ^ (1 << i), 1  # U or L
        for gone, dest in jumps:
            if p & gone == gone and not p & dest:
                yield p ^ gone ^ dest, 1

    dist = {full: 0}
    todo = [(0, full)]
    while todo:
        d, p = heappop(todo)
        if dist[p] != d:
            continue
        for q, w in moves(p):
            if q not in dist or dist[q] > d + w:
                dist[q] = d + w
                heappush(todo, (d + w, q))
    assert len(dist) == full + 1
    masks = [(1 << i) | (1 << j) for i, j in edges]
    terminal = [p for p in dist if all(p & m != m for m in masks)]
    alpha = max(p.bit_count() for p in terminal)
    optimum = min(dist[p] for p in terminal)
    assert optimum == len(steps) + 1

    @cache
    def matching(p):
        return max((1 + matching(p ^ m) for m in masks if p & m == m), default=0)

    nu = matching(full)
    if name == "J":
        assert max(p.bit_count() for p in terminal if not p & 1) == alpha
        assert matching(full - 1) == nu
    return alpha, nu, optimum, sum(d < optimum for d in dist.values())


def replay(k, j, s, price):
    # The centre is 0. Each local vertex is shifted by its branch offset.
    edges = set()
    offsets = []
    n = 1
    for name in ["J"] * (k-j) + ["J+"] * j + ["S"] * s:
        size, branch, root, _, _ = BOARDS[name]
        offsets.append((n, name))
        edges.add((0, n+root))
        edges.update((n+u, n+v) for u, v in branch)
        n += size
    assert len(offsets) == k+s and n == 1 + 14*k + j + 5*s
    pegs = set(range(n))
    cost = 0

    def jump(i, v, w):
        nonlocal cost
        assert i in pegs and v in pegs and w not in pegs and i != v
        assert tuple(sorted((i, v))) in edges and tuple(sorted((v, w))) in edges
        pegs.difference_update((i, v))
        pegs.add(w)
        cost += 1

    def ordinary(b, steps):
        for i, v, w in steps:
            jump(b+i, b+v, b+w)

    def from_u(b, name):
        _, _, root, partner, steps = BOARDS[name]
        jump(b+partner, b+root, 0)
        ordinary(b, steps)

    def take_s(index):
        nonlocal cost
        b, name = offsets[k+index]
        assert name == "S"
        if 0 not in pegs:
            pegs.add(0)  # C at the centre
        assert b in pegs and (0, b) in edges
        pegs.difference_update((0, b))  # U at the centre
        cost += 1
        ordinary(b, AFTER_D)

    if price == "h":
        for i in range(k):
            take_s(i)
            from_u(*offsets[i])
        for i in range(k, s):
            take_s(i)
    else:
        assert price == "A"
        for b, name in offsets:
            pegs.remove(0)  # D at the centre, free for A
            from_u(b, name)
        pegs.remove(0)
    assert 0 not in pegs and not any(u in pegs and v in pegs for u, v in edges)
    assert cost == 8*k - j + 3*s


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled.")
    for name in BOARDS:
        print(name, *local(name))
    count = 0
    for k in range(1, 5):
        for j in range(k+1):
            for s in (k+1, k+2):
                for price in ("h", "A"):
                    replay(k, j, s, price)
                    count += 1
    print("replays", count)
