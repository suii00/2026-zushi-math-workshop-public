"""Independent assignment and move checks for InducedSpokes.md."""
from functools import cache
from itertools import combinations_with_replacement
from check_many_spokes_small import shared


def deficient(rows):
    # A failing subset must be among the rows contained in its union.
    for pool in range(16):
        if sum(not (e & ~pool) for e in rows) > pool.bit_count()+1:
            return True
    return False


@cache
def inject(rows, used=0):
    if not rows:
        return True
    mask = rows[0] & ~used
    while mask:
        e = mask & -mask
        if inject(rows[1:], used | e):
            return True
        mask -= e
    return False


def representatives(t):
    total = valid = forced = 0
    for rows in combinations_with_replacement(range(16), t):
        total += 1
        if deficient(rows):
            continue
        valid += 1
        forced += not inject(rows)
        assert any(inject(rows[:i]+rows[i+1:]) for i in range(t))
    return total, valid, forced


def crossing():
    # Four pairs (1,2), ... (7,8). Every far endpoint sees a
    # different pair. Only three near endpoints can be designated.
    n = 18
    adj = {1 << i: 0 for i in range(n)}

    def edge(a, b):
        adj[1 << a] |= 1 << b
        adj[1 << b] |= 1 << a

    for i in range(13, 18):
        for j in (0, 9, 10, 11, 12, *range(13, i)):
            edge(i, j)
    for a in (1, 3, 5, 7):
        edge(0, a)
        edge(a, a+1)
    for a, u, v in ((1, 9, 10), (5, 11, 12)):
        if a != 1:
            edge(a, u)
        edge(a+1, v)
        for i in (a+2, a+3):
            edge(i, u)
            edge(i, v)
        edge(a, a+3)
        edge(a+1, a+2)
    full = (1 << n)-1
    inside = sum(1 << i for i in (0, 9, 10, 11, 12))
    near = sum(1 << i for i in (1, 3, 5, 7))
    assert not any(adj[i] & near for i in adj if i & near)
    rows = tuple((adj[i] & (inside-1)) >> 9 for i in adj if i & near)
    assert not inject(rows) and inject(rows[1:])

    @cache
    def alpha(m):
        if not m:
            return 0
        i = m & -m
        return max(alpha(m-i), 1+alpha((m-i) & ~adj[i]))

    matching = [(i, i+1) for i in (1, 3, 5, 7)]
    matching += list(zip((0, 9, 10, 11, 12), range(13, 18)))
    assert all(adj[1 << i] & (1 << j) for i, j in matching)
    assert sum((1 << i)+(1 << j) for i, j in matching) == full

    jumps = [(i+j, z) for j in adj for i in adj if adj[j] & i
             for z in adj if z != i and adj[j] & z]

    @cache
    def end(m):
        return max((end(m-p+z) for p, z in jumps if m & (p+z) == p),
                   default=m.bit_count())

    k = alpha(full)
    f = max(end(full-i) for i in adj)
    assert k == inside.bit_count() and 2*f >= k
    return n, k, len(matching), f, rows


def borrow():
    # h has three neighbours j, a, b. The latter two have one
    # additional leaf each. Restore h and j without touching j's subtree.
    h, j, a, b, x, y = range(6)
    edges = {(h, j), (h, a), (h, b), (a, x), (b, y)}
    edges |= {(v, u) for u, v in edges}
    board = {j, a, b, x, y}
    for v, w, z in ((x, a, h), (j, h, a), (y, b, h), (a, h, j)):
        assert (v, w) in edges and (w, z) in edges and v != z
        assert {v, w} <= board and z not in board
        board.difference_update((v, w))
        board.add(z)
    assert board == {j}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    for t in range(3, 6):
        print(t, representatives(t), flush=True)
    borrow()
    print('borrow passed')
    print('overlap', shared())
    print('crossing', crossing())
