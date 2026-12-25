"""Replay the lower-bound plays after each possible shortcut cut on sample boards.

The core is a clique less one edge. The examples test the constructive
direction only, without the numerical obstruction imposed on a large core.
"""
from itertools import product


def replay(k, square, length, m, cut, i, size=512):
    assert length > i >= 4 and i % 2 == 0 and cut in range(m + 1)
    assert not square or k == 2
    core = set(range(-size, 0))
    keep = {-1, -2}
    q = -2 if m % 2 == 0 else -5
    C = {-3, -4} if length % 2 else {-1, -3}
    root = 2 if square else 1
    graph = {u: set() for u in core}

    def path(*p):
        for a, b in zip(p, p[1:]):
            graph.setdefault(a, set()).add(b)
            graph.setdefault(b, set()).add(a)

    def adj(x, y):
        if x < 0 and y < 0:
            return x != y and not {x, y} <= keep
        return y in graph[x]

    extra = []
    if square:
        path(2, 3, 4, 5, 6, 7, 4)
        path(2, 8, 9, 10, 11, 12, 9)
    else:
        path(1, 2, 3, 7, 8, 9)
        path(3, 10, 11, 12)
        path(1, 4, 5, 6)
        for j in range(2*k-4):
            a = 13 + 3*j
            extra.append(a)
            path(3, a, a+1, a+2)
    t = [root] + list(range(6*k+1, 6*k+length+1))
    path(*t)
    for c in C:
        path(t[-1], c)
    y = list(range(t[-1]+1, t[-1]+m+1))
    path(t[i], *y[:cut])
    path(*y[cut:], q)
    pegs = set(graph) - {root}
    moves = 0

    def jump(a, b, c):
        nonlocal moves
        assert len({a, b, c}) == 3 and adj(a, b) and adj(b, c)
        assert a in pegs and b in pegs and c not in pegs
        pegs.difference_update([a, b])
        pegs.add(c)
        moves += 1

    if square:
        head = {3, 7, 8, 10}
        jump(4, 3, 2)
        jump(t[1], 2, 3)
        jump(6, 5, 4)
        jump(4, 3, 2)
        jump(8, 2, 3)
        jump(10, 9, 8)
        jump(12, 11, 10)
    else:
        head = {2, 4, 6, 9, 10}
        jump(3, 2, 1)
        jump(t[1], 1, 2)
        jump(5, 4, 1)
        jump(2, 1, 4)
        jump(8, 7, 3)
        jump(10, 3, 2)
        jump(12, 11, 10)
        for a, b in zip(extra[::2], extra[1::2]):
            jump(a+1, a, 3)
            jump(b, 3, a)
            jump(b+2, b+1, b)
            head.update([a, a+2, b])
    assert len(head) == (4 if square else 3*k-1)
    for j in range(1, length-1, 2):
        jump(t[j+2], t[j+1], t[j])
    if length % 2:
        jump(-6, -3, t[-1])
    else:
        jump(-3, t[-1], t[-2])
    assert pegs - core == head | set(t[1::2]) | set(y)
    goal = head | set(t[1::2]) | set(y[::2]) | keep

    # Explicit parents toward the core on the detached pieces and the tail.
    parent = dict(zip(t[i:-1], t[i+1:]))
    parent[t[-1]] = -3
    for branch, first in ((y[:cut], t[i]), (y[cut:][::-1], q)):
        for v in branch:
            parent[v], first = first, v
    depth = dict.fromkeys(core, 0)
    for x, p in reversed(list(zip(t[i:], t[i+1:]+[-3]))):
        depth[x] = depth[p]+1
    for x in y[:cut]+y[cut:][::-1]:
        depth[x] = depth[parent[x]]+1

    def holes():
        return core - pegs

    def occupied(exclude=()):
        return (core & pegs) - keep - set(exclude)

    def replenish():
        if len(holes() - keep) <= 2:
            x, z = list(occupied())[:2]
            jump(x, z, next(iter(holes())))
        assert len(holes()) >= 2

    def set_at(v, on, avoid=None):
        if (v in pegs) == on:
            return
        if v < 0:
            x, z = list(occupied([v, avoid]))[:2]
            if on:
                jump(x, z, v)
            else:
                jump(v, x, next(iter(holes() - keep - {avoid})))
            return
        a = parent[v]
        b = parent[a] if a >= 0 else -7
        set_at(a, True)
        set_at(b, on, a)
        jump(b, a, v) if on else jump(v, a, b)
        replenish()

    replenish()
    for v in sorted(parent, key=depth.get, reverse=True):
        set_at(v, v in goal)
    for v in keep:
        set_at(v, True)
    assert keep <= pegs and pegs - core == goal - core
    jump(-1, next(iter(occupied())), next(iter(holes() - keep)))
    while len(occupied()) > 2:
        x, z = list(occupied())[:2]
        jump(x, z, next(iter(holes() - keep)))
    jump(*occupied(), -1)
    assert pegs == goal
    assert all(not adj(x, z) for x in pegs for z in pegs if x != z)
    assert moves == len(graph)-1-len(goal)
    return moves


if __name__ == "__main__":
    count = moves = 0
    for (k, square), length, m in product(
            [(2, True), (2, False), (3, False), (4, False), (5, False)],
            (10, 11), range(7)):
        for split in range(m + 1):
            moves += replay(k, square, length, m, split, 6)
            count += 1
    for square, length, i, split in product(
            (False, True), (18, 19), range(4, 15, 2), range(2)):
        moves += replay(2, square, length, 1, split, i)
        count += 1
    print("complete plays", count, "jumps", moves)
