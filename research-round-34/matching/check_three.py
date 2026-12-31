"""問題13。道上の黒一点で切り替える手順と六種類の下界を検算する。"""

from itertools import combinations_with_replacement, permutations, product

from check_lengths import Board


# 二倍した値のみ使う。
BOUNDS = ((16, 6), (15, 10), (12, 12), (10, 20), (8, 23), (6, 31))


def edge(s, t):
    """第一の道の R または R からの切替と、第二の道の Q。"""
    cost = 6*s
    if s >= 2 and t >= 1:
        cost = min(cost, s+10)
    return 4*t-cost


def pair(data):
    a = c = -1000
    for (s, i), (t, j) in permutations(data):
        x = i[0] + j[1] - 20
        a = max(a, x + edge(s, t))
        c = max(c, x + edge(s, t) - 10)
        if s >= 1 and t >= 2:
            c = max(c, x + 4*t - s - 15)
    return a, c


def triple(data):
    a = c = -1000
    for (s, i), (t, j), (r, k) in permutations(data):
        a = max(a, i[0] + j[1] + k[0] - 26 - s + edge(r, t))
        # 第二の道で最初の一手。他の二本はその順の P の二本組。
        c = max(c, j[1] + 4*t + 4 + i[0] + k[1] + edge(s, r) - 20)
    return a, c


def local():
    for size, limit in ((2, 7), (3, 12)):
        count = 0
        outcomes = set()
        cases = list(product(range(limit), BOUNDS))
        for d in combinations_with_replacement(cases, size):
            if sum(n in (1, 2) for n, _ in d) > 1:
                continue
            count += 1
            if size == 2:
                x, y = pair(d)
                assert x >= 1
                a, c = 14+x, 14+y
            else:
                a, c = triple(d)
            assert any(a >= i and c >= j for i, j in BOUNDS), (d, a, c)
            outcomes.add((a, c))
        low = [(a, c) for a, c in sorted(outcomes)
               if not any(i <= a and j <= c and (i, j) != (a, c)
                          for i, j in outcomes)]
        print("bounds", size, count, low)


def check_switch(s, t, mode, change):
    board = Board([s, t], mode)
    jump = board.jump
    w, b = board.sides[0]
    z, _ = board.sides[1]
    if mode == "Q":
        jump(z[0], 0, 1)
        board.side(1, "Q")
        jump(b[0], w[0], 0)
        board.side(0, "H")
        chosen = b[0]
        hole = w[0]
        target = 7 + 8 + 3 + 2*t - s/2 - 17.5
        finish = [(z[0], 0, w[0])]
        y = board.sides[1][1]
        original = [(0, z[0], y[0]), (z[1], y[0], z[0])]
    else:
        jump(b[0], w[0], 0)
        jump(z[0], 0, w[0])
        board.side(1, "Q")
        jump(b[1], w[1], b[0])
        board.side(0, "H", 1)
        chosen = b[1]
        hole = w[1]
        target = 7 + 8 + 3 + 2*t - (s+10)/2 - 10
        finish = [(w[0], b[0], w[1])]
        original = [(b[0], w[0], 0), (z[0], 0, w[0])]
    del board.own[chosen]
    # S の割り当ては末端側へ向ける。
    for k, v in enumerate(b[:-1]):
        if v in board.own:
            board.own[v] = w[k+1]
    assert chosen in board.pegs and hole not in board.pegs
    assert hole not in board.own.values()
    assert board.adj[hole].isdisjoint(board.own)
    if change:
        # 外への一手。外の黒点とその白い穴を追加して再生する。
        outside = board.add(chosen)
        blank = board.add(outside)
        board.pegs.add(outside)
        jump(chosen, outside, blank)
        for move in finish:
            jump(*move)
    else:
        for move in original:
            jump(*move)
    expected = set(board.own)
    if not change:
        expected.add(chosen)
    assert board.black & board.pegs == expected
    assert all(board.adj[v].isdisjoint(board.pegs) for v in board.pegs)
    assert 7*len(board.black) + 2 - 5*(board.cost + len(board.own)/2) == target
    for v, u in board.own.items():
        assert u in board.adj[v] and u not in board.pegs
        assert chosen not in board.adj[u]


def sequences():
    for mode in ("P", "Q"):
        count = 0
        for s, t in product(range(1, 13), repeat=2):
            if (mode == "P" and s < 2) or (mode == "Q" and t < 2):
                continue
            for change in (False, True):
                check_switch(s, t, mode, change)
                count += 1
        print("switch", mode, count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    local()
    sequences()
