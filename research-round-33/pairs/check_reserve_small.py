"""Independent jump checks for Reserve.md. Bit positions label the vertices."""
from collections import deque
from functools import cache
from itertools import combinations


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask -= b


def board(n, edges):
    a = [0] * n
    for i, j in edges:
        assert 0 <= i < n and 0 <= j < n and i != j
        a[i] |= 1 << j
        a[j] |= 1 << i
    full = (1 << n) - 1

    @cache
    def play(holes):
        value = -1
        for x in bits(holes):
            for y in bits(a[x] & ~holes):
                for z in bits(a[y] & ~holes):
                    value = max(value, play(holes ^ (1 << x) ^ (1 << y) ^ (1 << z)))
        return n - holes.bit_count() if value == -1 else value

    def pair(x):
        return play(1 << x) + max(play((1 << x) | (1 << y)) for y in bits(a[x]))

    def paths(p):
        chosen = [None] * n
        chosen[p] = 1 << p
        queue = deque([p])
        while queue:
            x = queue.popleft()
            for y in bits(a[x]):
                if chosen[y] is None:
                    chosen[y] = chosen[x] | (1 << y)
                    queue.append(y)
        return chosen

    assert all(paths(0)) and full.bit_count() == n
    return play, pair, paths


def floor_over_sets(play, core, anchor):
    best = None
    x = core
    while x:
        if x & anchor:
            z = play(x)
            best = z if best is None else min(best, z)
        x = (x - 1) & core
    assert best is not None
    return best


def small():
    tested = hits = 0
    for n in range(2, 5):
        es = list(combinations(range(n), 2))
        for mask in range(1 << len(es)):
            edges = [es[j] for j in bits(mask)]
            reach = 1
            for _ in range(n):
                for i, j in edges:
                    if reach & ((1 << i) | (1 << j)):
                        reach |= (1 << i) | (1 << j)
            if reach != (1 << n) - 1:
                continue
            play, _, paths = board(n, edges)
            for a in range(n):
                for b in range(n):
                    if a == b:
                        continue
                    # Two centers with two private leaves each. Root is a.
                    graph = edges + [(a, n), (b, n+3)]
                    graph += [(v, v+i) for v in (n, n+3) for i in (1, 2)]
                    _, pair, _ = board(n + 6, graph)
                    core = paths(a)[b]
                    q = next(j if i == a else i for i, j in edges
                             if a in (i, j) and (core >> i) & (core >> j) & 1)
                    mu = floor_over_sets(play, core, (1 << a) | (1 << q))
                    margin = pair(a) - (2*2 + 2 + 2*mu - 1)
                    assert margin >= 0
                    tested += 1
                    hits += margin == 0
    print("cores", tested, hits)


def nine():
    cycle = [(i, (i+1) % 9) for i in range(9)]
    chords = [e for e in combinations(range(9), 2) if e[1]-e[0] not in (1, 8)]
    boards = tests = tight = 0
    for k in range(3):
        for extra in combinations(chords, k):
            play, _, paths = board(9, cycle + list(extra))
            boards += 1
            for i in range(9):
                for core in paths(i):
                    assert core.bit_count() <= 5
                    if core == 1 << i:
                        core |= 1 << ((i+1) % 9)
                    value = floor_over_sets(play, core, core)
                    assert value >= 2
                    tests += 1
                    tight += value == 2
    print("nine", boards, tests, tight)
    # One copy of the example in section 4. The marked root is the hub 9.
    edges = cycle + [(9, 0), (9, 10), (4, 11), (11, 12), (11, 13), (11, 14)]
    play, pair, _ = board(15, edges)
    print("hub", play(1 << 9), pair(9))
    assert pair(9) >= 8


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    small()
    nine()
