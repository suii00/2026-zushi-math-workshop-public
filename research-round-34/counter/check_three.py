"""Replay the pairing and three-choice arguments on the remaining triangles."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check_third import graph, vertices


STAT = Counter()


def pair(groups, white):
    remaining = list(groups)
    result = []
    for w, hood in enumerate(white):
        assert all((hood & q).bit_count() <= 1 for q in groups)
        available = [q for q in remaining if hood & q]
        while len(available) >= 2:
            g = available.pop()
            h = available.pop()
            result.append((g, h, w))
            remaining.remove(g)
            remaining.remove(h)
            STAT["pairs"] += 1
            if len(available) >= 2:
                STAT["reuse"] += 1
    return remaining, result


def board(t, p, s, white):
    # Black vertices consist of t triangles, p edges, and s singletons.
    n = 3 * t + 2 * p + s
    full = (1 << n) - 1
    assert len(white) == n
    assert all((hood >> i) & 1 and 0 <= hood <= full for i, hood in enumerate(white))
    groups = [7 << (3 * j) for j in range(t)]
    edges = [(i, i + 1) for i in range(3 * t, n - s, 2)]
    black = graph(n, edges + [e for g in groups for e in combinations(vertices(g), 2)])
    row = list(black) + white
    for w, hood in enumerate(white):
        for i in vertices(hood):
            row[i] |= 1 << (n + w)
    selected, pairs = pair(groups, white)
    q = len(selected)
    u = t + p
    assert sorted(selected + [v for g, h, w in pairs for v in (g, h)]) == groups
    assert all((hood & sum(selected)).bit_count() <= 1 for hood in white)

    def jump(x, y, z):
        nonlocal state
        assert len({x, y, z}) == 3 and state >> x & 1 and state >> y & 1 and not (state >> z & 1)
        assert row[x] >> y & 1 and row[y] >> z & 1
        state ^= (1 << x) | (1 << y) | (1 << z)
        STAT["jumps"] += 1

    def independent(mask):
        return all(not (row[i] & mask) for i in vertices(mask))

    def conflict(mask):
        for v in vertices(mask):
            if row[v] & state:
                w = next(vertices(row[v] & state))
                assert v < n <= w
                return v, w
        return None

    state = full
    for g, h, w in pairs:
        a = next(vertices(g & white[w]))
        b = next(vertices(h & white[w]))
        z = next(vertices(g & ~white[w]))
        jump(z, a, n + w)
        jump(b, n + w, a)
        for group in (g, h):
            c, d = vertices(group & state)
            jump(c, d, next(vertices(group & ~state)))
    assert state & ~full == 0
    for x, y in edges:
        jump(x, y, n + y)
    for g in selected:
        x, y, _ = vertices(g)
        jump(x, y, n + y)
    goal = (state & full) | sum(1 << y for x, y in edges)
    assert independent(goal) and (state & full).bit_count() == t + s
    while (c := conflict(state & full)) is not None:
        v, w = c
        if goal >> (w - n) & 1:
            jump(v, w, w - n)
        else:
            jump(w, v, n + v)
    assert independent(state)
    first = state.bit_count()
    assert first >= t + s - q

    # Outside matching first. Simulate only the second set of transfers
    # while deciding which endpoint in each selected triangle to retain.
    state = full
    for x, y in edges:
        jump(x, y, n + y)
    for g in groups:
        if g not in selected:
            x, y, _ = vertices(g)
            jump(x, y, n + y)
    area = sum(selected)
    while (c := conflict(state & full & ~area)) is not None:
        v, w = c
        jump(w, v, n + v)
    old = state >> n
    assert old.bit_count() == u - q
    marked = {g: max(vertices(g), key=lambda v: (row[v] & state).bit_count())
              for g in selected}
    candidates = area ^ sum(1 << y for y in marked.values())
    initial = sum((white[w] & candidates).bit_count() for w in vertices(old))
    assert 3 * initial <= 2 * (u - q)
    whites = old | sum(1 << y for y in marked.values())
    outside = state & full & ~area
    replay = []
    while True:
        c = next(((w, next(vertices(white[w] & outside))) for w in vertices(whites)
                  if white[w] & outside), None)
        if c is None:
            break
        w, v = c
        replay.append((w, v))
        whites ^= (1 << w) | (1 << v)
        outside ^= 1 << v
    assert whites & old == old and whites.bit_count() == u
    debt = keep = 0
    for g, y in marked.items():
        r, x = sorted(vertices(g & candidates), key=lambda v: (row[v] & (whites << n)).bit_count())
        jump(x, y, n + y)
        keep |= 1 << r
        debt += (row[r] & (whites << n)).bit_count()
    for w, v in replay:
        jump(n + w, v, n + v)
    assert state == (whites << n) | keep | outside
    assert 2 * debt <= initial + q
    if debt and 6 * debt == 2 * u + q:
        STAT["tight"] += 1
    middle = state
    for r in vertices(keep):
        while row[r] & state:
            jump(next(vertices(row[r] & state)), r, n + r)
            if not (row[n + r] & state):
                break
            v = next(vertices(row[n + r] & state))
            assert outside >> v & 1
            jump(v, n + r, r)
            STAT["restore"] += 1
    assert independent(state)
    second = state.bit_count()
    assert second >= u + q - debt and 6 * second >= 4 * u + 5 * q
    state = middle
    while (c := conflict(state & full)) is not None:
        v, w = c
        jump(w, v, n + v)
    assert independent(state)
    third = state.bit_count()
    assert third >= u
    assert 17 * max(first, second, third) >= 5 * n
    STAT["boards"] += 1


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for t, p, s in [(1, 1, 0), (2, 0, 0)]:
        STAT.clear()
        n = 3 * t + 2 * p + s
        legal = [m for m in range(1 << n) if all(((m >> (3 * i)) & 7).bit_count() <= 1
                                                 for i in range(t))]
        for white in product(*[[m for m in legal if m >> w & 1] for w in range(n)]):
            board(t, p, s, list(white))
        print("all", t, p, s, STAT["boards"], STAT["jumps"])
    STAT.clear()
    white = [1 << i for i in range(15)]
    for w, v in [(7, 0), (9, 1), (11, 2), (0, 12), (3, 13), (12, 4), (13, 5), (1, 14)]:
        white[w] |= 1 << v
    board(2, 3, 3, white)
    assert STAT["tight"] and STAT["restore"]
    rng = Random(17399)
    for t in range(1, 8):
        for _ in range(200):
            p, s = rng.randrange(7), rng.randrange(8)
            n = 3 * t + 2 * p + s
            white = [1 << i for i in range(n)]
            for w in range(n):
                for i in range(t):
                    if w // 3 != i and rng.randrange(6) == 0:
                        white[w] |= 1 << (3 * i + rng.randrange(3))
                white[w] |= rng.randrange(1 << (n - 3 * t)) << (3 * t)
            board(t, p, s, white)
    keys = ["boards", "jumps", "pairs", "reuse", "tight", "restore"]
    assert all(STAT[k] for k in keys)
    print("sample", *(STAT[k] for k in keys))


if __name__ == "__main__":
    main()
