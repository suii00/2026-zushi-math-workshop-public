"""問題13。九点枝の局所下界と、二本を同時に使う手順を検査。"""

from heapq import heappop, heappush
from itertools import permutations, product

EDGES = [(j, j+1) for j in range(6)] + [(4, 7), (7, 8)]
QUIET = ["210", "432", "654", "743", "234"]
LEFT = ["321", "743", "654", "345", "012"]
RIGHT = ["210", "432", "654", "745"]


def jump(state, edges, a, b, c):
    assert len({a, b, c}) == 3
    assert (a, b) in edges or (b, a) in edges
    assert (b, c) in edges or (c, b) in edges
    assert a in state and b in state and c not in state
    state.difference_update([a, b])
    state.add(c)


def words(state, edges, moves, offset=0):
    for name in moves:
        jump(state, edges, *(offset+int(x) for x in name))


def check_one():
    """全状態上で最短距離が各一手の不等式を満たすことを照合する。"""
    adj = set(EDGES) | {(y, x) for x, y in EDGES}
    triples = [(1 << x, 1 << y, 1 << z) for x, y, z in permutations(range(9), 3)
               if (x, y) in adj and (y, z) in adj]

    def moves(s):
        yield s ^ 1, s & 1                       # D または C
        if s & 1:
            yield s ^ 3, 1                       # U または L
        for x, y, z in triples:
            if s & x and s & y and not s & z:
                yield s ^ x ^ y ^ z, 1

    dist = [10**6] * 512
    dist[511] = 0
    queue = [(0, 511)]
    while queue:
        d, s = heappop(queue)
        if dist[s] == d:
            for u, cost in moves(s):
                if d + cost < dist[u]:
                    dist[u] = d + cost
                    heappush(queue, (d+cost, u))

    assert dist[511] == 0
    count = 0
    best = [10**6]*2
    for s in range(512):
        for u, cost in moves(s):
            assert dist[u] <= dist[s]+cost
        if all(not (s >> x & s >> y & 1) for x, y in EDGES):
            count += 1
            hit = bool(s & ((1 << 5) | (1 << 7)))
            best[hit] = min(best[hit], dist[s])
    assert best == [6, 5]
    for moveset, expected in [(QUIET, {0, 4, 8}), (RIGHT, {0, 2, 5, 8})]:
        state = set(range(1, 9))
        words(state, EDGES, moveset)
        assert state == expected
    return count, best


def check_pairs():
    """接点での準備と、準備後の二本の処理を別々に再生する。"""
    edges = EDGES + [(a+9, b+9) for a, b in EDGES]
    hub = edges + [(0, 18), (9, 18), (18, 19)]
    start = set(range(18)) - {1, 9}
    for occupied in (0, 1):
        pegs = set(range(18+occupied))
        if occupied:
            jump(pegs, hub, 9, 18, 19)
        jump(pegs, hub, 1, 0, 18)
        if occupied:
            jump(pegs, hub, 19, 18, 0)
        else:
            jump(pegs, hub, 9, 18, 0)
        assert pegs == start

    pegs = start.copy()
    words(pegs, edges, LEFT)
    words(pegs, edges, RIGHT, 9)
    assert pegs == {2, 5, 8, 9, 11, 14, 17}

    # 二つの枝で 5,6 と 7,8 の交換は別々にできる。
    for first, second in product((0, 1), repeat=2):
        def label(x):
            side, i = divmod(x, 9)
            if (first, second)[side] and i >= 5:
                i = 5 + (i-5+2) % 4
            return 9*side+i

        pegs = start.copy()
        linked = edges + [(label(5), label(14))]
        for step in [(11, 10, 9), (13, 12, 11), (5, 14, 13), (3, 4, 5),
                     (8, 7, 4), (16, 13, 14), (5, 14, 13)]:
            jump(pegs, linked, *map(label, step))
        assert pegs == {label(x) for x in [0, 2, 4, 6, 9, 11, 13, 15, 17]}


def check_root():
    # x=10, z=9. 二本目があるときは 11 をその 0 とする。
    single = ["U9 210 432 654 743 234",
              "D 321 543 874 432 U0 a90",
              "U3 012 a90 543 874 U3",
              "D 543 874 U2 012 a90",
              "U5 234 012 a90 U7",
              "D 745 234 012 a90 D",
              "U5 745 234 012 a90 456"]
    total = 0
    for arm in (1, 2):
        a = 9+arm
        edges = EDGES + [(0, 9), (9, 10), (9, a)]
        for root, row in enumerate(single):
            if root == 0 and arm == 2:
                row = "U1 a90 321 543 874 432 U1"
            s = set(range(a+1))
            assert len(row.split()) <= 7
            for token in row.split():
                if token == "D":
                    assert root in s
                    s.remove(root)
                elif token[0] == "U":
                    v = int(token[1])
                    assert root in s and v in s
                    assert (v, root) in edges or (root, v) in edges
                    s.difference_update((root, v))
                else:
                    jump(s, edges, *(a if c == "a" else int(c) for c in token))
            assert s <= {0, 2, 4, 6, 8, 10}
            total += 1
    return total


if __name__ == "__main__":
    print("one", *check_one())
    check_pairs()
    print("openings 2 separate 1 linked 4 root", check_root())
