"""Check the two stages of marking and the exchange for heavily hit pairs."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check_third import graph, vertices


STAT = Counter()


def play(q, x, r, hood):
    # A reduced position has q full triangles, x independent outside black
    # vertices, and r old white tokens. Black v is assigned white n+v.
    t = 3 * q
    n = t + x
    u = q + r
    full = (1 << n) - 1
    area = (1 << t) - 1
    groups = [7 << (3 * j) for j in range(q)]
    assert len(hood) == n + r
    for w, row in enumerate(hood):
        assert 0 <= row <= full
        assert all((row & g).bit_count() <= 1 for g in groups)
        assert row >> w & 1 if w < n else row <= area
    black = graph(n, (e for g in groups for e in combinations(vertices(g), 2)))
    row = list(black) + hood
    for w, neighbors in enumerate(hood):
        for i in vertices(neighbors):
            row[i] |= 1 << (w + n)
    start = ((1 << r) - 1) << n
    outside = full ^ area
    whites = start
    replay = []
    marks = {}
    survivors = {}

    def transfer(w, v):
        nonlocal whites
        replay.append((w + n, v, v + n))
        assert whites >> w & 1 and not (whites >> v & 1)
        whites ^= (1 << w) | (1 << v)

    def forward(w):
        nonlocal outside
        while hood[w] & outside:
            v = next(vertices(hood[w] & outside))
            transfer(w, v)
            outside ^= 1 << v
            w = v
        assert all(not (hood[j] & outside) for j in vertices(whites))

    def hits(v):
        return (row[v] & (whites << n)).bit_count()

    def mark(g, y):
        nonlocal whites
        assert g not in marks and g >> y & 1
        assert not (whites >> y & 1)
        marks[g] = y
        whites |= 1 << y
        forward(y)

    def stats(todo):
        pairs = [sorted(hits(v) for v in vertices(g ^ (1 << marks[g]))) for g in todo]
        return sum(a + b for a, b in pairs), sum(a > 0 for a, b in pairs)

    while True:
        active = [(g, max(vertices(g), key=hits)) for g in groups if g not in marks]
        choice = next(((g, y) for g, y in active if hits(y)), None)
        if choice is None:
            break
        mark(*choice)
    p = len(marks)
    STAT["early"] += p
    STAT["late"] += q - p
    for g in groups:
        if g not in marks:
            mark(g, next(vertices(g)))
    assert whites.bit_count() == u
    todo = set(groups)
    initial, both = stats(todo)
    assert initial <= u - p and 3 * initial <= 2 * u + q
    assert 2 * both <= q + p
    assert 6 * (initial + both) <= 5 * u + 4 * q

    while True:
        heavy = next((g for g in groups if g in todo and
                      all(hits(v) >= 2 for v in vertices(g ^ (1 << marks[g])))), None)
        if heavy is None:
            break
        old_n, old_d = stats(todo)
        todo.remove(heavy)
        v = next(vertices(heavy ^ (1 << marks[heavy])))
        survivors[heavy] = v
        w = next(vertices((row[v] >> n) & whites))
        transfer(w, v)
        forward(v)
        new_n, new_d = stats(todo)
        delta = new_d - old_d + 1
        assert delta in (0, 1) and new_n <= old_n - 3
        assert old_n - 2 * old_d >= new_n - 2 * new_d + 1 + 2 * delta
        STAT["surrender"] += 1
        STAT["new"] += delta
    _, affected = stats(todo)
    loss = q - len(todo) + affected
    assert 3 * loss <= initial + both
    for g in todo:
        survivors[g] = min(vertices(g ^ (1 << marks[g])), key=hits)
        assert hits(survivors[g]) <= 1

    state = full | (start << n)

    def jump(i, j, k):
        nonlocal state
        assert len({i, j, k}) == 3 and row[i] >> j & 1 and row[j] >> k & 1
        assert state >> i & 1 and state >> j & 1 and not (state >> k & 1)
        state ^= (1 << i) | (1 << j) | (1 << k)
        STAT["moves"] += 1

    # All triangle openings commute with all earlier outside transfers.
    for g, y in marks.items():
        jump(next(vertices(g ^ (1 << y) ^ (1 << survivors[g]))), y, n + y)
    for move in replay:
        jump(*move)
    keep = sum(1 << survivors[g] for g in todo)
    assert state == (whites << n) | outside | keep
    for v in vertices(keep):
        if row[v] & state:
            jump(next(vertices(row[v] & state)), v, n + v)
            if row[n + v] & state:
                z = next(vertices(row[n + v] & state))
                assert outside >> z & 1
                jump(z, n + v, v)
                STAT["returns"] += 1
    assert all(not (row[v] & state) for v in vertices(state))
    f = state.bit_count()
    assert f >= u + q - loss and 18 * f >= 13 * u + 14 * q
    STAT["boards"] += 1


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for q, x, r in [(1, 0, 5), (1, 2, 1), (2, 1, 1)]:
        STAT.clear()
        t, n = 3 * q, 3 * q + x
        private = [[(1 << j) | (k << t) for k in range(1 << x)] for j in range(t)]
        contacts = [0] + [1 << j for j in range(t)]
        other = [[c | (k << t) for c in contacts for k in range(1 << x) if k >> j & 1]
                 for j in range(x)]
        for h in product(*private, *other, *([contacts] * r)):
            play(q, x, r, list(h))
        print("all", q, x, r, STAT["boards"], STAT["moves"])
    STAT.clear()
    # A first group receives two attacks per candidate. On surrender its
    # new white goes through the outside vertex and hits the other group.
    h = [1 << j for j in range(7)]
    h[1] |= 1 << 6
    h[6] |= 1 << 5
    play(2, 1, 8, h + [1 << j for j in (0, 0, 1, 1, 2, 2, 3, 4)])
    assert STAT["new"] == 1
    rng = Random(14471)
    for q in range(1, 8):
        for _ in range(200):
            r, x = rng.randrange(9 * q + 1), rng.randrange(12)
            t = 3 * q
            h = [(1 << i) | (rng.randrange(1 << x) << t) for i in range(t)]
            h.extend((1 << (t + i)) | (rng.randrange(1 << x) << t)
                     | (1 << rng.randrange(t)) for i in range(x))
            h.extend(1 << rng.randrange(t) for i in range(r))
            play(q, x, r, h)
    keys = ["boards", "moves", "early", "late", "surrender", "new", "returns"]
    assert all(STAT[k] for k in keys)
    print("sample", *(STAT[k] for k in keys))


if __name__ == "__main__":
    main()
