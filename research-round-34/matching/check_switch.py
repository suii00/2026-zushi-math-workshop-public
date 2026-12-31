"""局所列を駒集合で再生し、切替を全ての黒終点の組合せで検査する。"""

from itertools import combinations

from check_half import ARM, T


# T は左側の通常列。右側の通常列は第1稿の R と異なる。
RIGHT = [(3, 2, 1), (9, 4, 3), (6, 5, 4), (4, 3, 2), (2, 1, 0),
         (8, 7, 6), (11, 10, 9)]
LEFT_OUT = [(3, 4, 9), (1, 2, 3), (6, 5, 4), (4, 3, 2), (8, 7, 6),
            (10, 9, 4), (12, 11, 10)]
RIGHT_OUT = [(5, 4, 9), (2, 3, 4), (7, 6, 5), (4, 5, 6), (10, 9, 4), (12, 11, 10)]

# 各組の初手 U の後。X だけは (x,z,0) を表す。
SPECIAL = [
    "X 14,0,1 2,1,0 4,3,2 6,5,4 8,7,6 11,10,5 5,6,7 13,12,11 16,15,14 "
    "0,14,15 18,17,16 16,15,14 20,19,18 23,18,17 22,21,20 25,24,23",
    "0,1,2 X 14,0,1 1,2,3 4,3,2 6,5,4 8,7,6 11,10,5 5,6,7 13,12,11 "
    "16,15,14 18,17,16 20,19,18 23,18,17 16,17,18 22,21,20 25,24,23 18,23,24",
    "2,3,4 0,1,2 X 14,0,1 2,1,0 7,6,5 5,4,3 9,8,7 11,10,5 13,12,11 "
    "16,15,14 14,0,1 18,17,16 20,19,18 23,18,17 17,16,15 22,21,20 25,24,23",
    "4,5,6 9,8,7 7,6,5 10,5,4 3,4,5 1,2,3 14,0,1 X 12,11,10 5,10,11 "
    "16,15,14 0,14,15 18,17,16 16,15,14 20,19,18 23,18,17 22,21,20 25,24,23",
    "6,7,8 4,5,6 11,10,5 6,5,4 3,4,5 1,2,3 14,0,1 X 13,12,11 16,15,14 "
    "0,14,15 18,17,16 16,15,14 20,19,18 23,18,17 22,21,20 25,24,23",
]


def board(k):
    # x と z は 27k, 27k+1。外の葉は一度も動かさない。
    x, z = 27 * k, 27 * k + 1
    adj = [set() for _ in range(z + 1)]
    black = {x}

    def edge(u, v):
        adj[u].add(v)
        adj[v].add(u)

    edge(x, z)
    for b in range(0, x, 27):
        black.add(b)
        edge(z, b)
        for t in b + 1, b + 14:
            edge(b, t)
            for u, v in ARM:
                edge(t + u, t + v)
            black.update(t + i for i in range(1, 13, 2))
    return adj, black, x, z


def play(row, regular, extra, matching):
    # 一つ目を特別な枝とする。row = -1 のときは x,z の U から始める。
    special = int(row >= 0)
    adj, black, x, z = board(special + regular)
    pegs = set(range(len(adj)))
    for u, v in extra:
        assert u in black and v in black and u != v
        adj[u].add(v)
        adj[v].add(u)
    h = 0

    def move(u, v, w=None):
        nonlocal h
        assert u in pegs and v in pegs and v in adj[u]
        if w is None:
            assert h == 0
        else:
            assert w in adj[v] and w not in pegs
            pegs.add(w)
        pegs.remove(u)
        pegs.remove(v)
        h += 1

    if special:
        move(2 * row, 2 * row + 1)
        for s in SPECIAL[row].split():
            if s == "X":
                move(x, z, 0)
            else:
                move(*map(int, s.split(",")))
        assert x not in pegs and z not in pegs
    else:
        move(x, z)

    fixed = {u for u in pegs & black if u < 27 * special}
    assert 2 * h + len(fixed) <= (40 if special else 2)
    side = {b + t + 9: t == 1 for b in range(27 * special, x, 27) for t in (1, 14)}
    if matching is None:
        return fixed, set(side)
    senders = {u for u, _ in matching if u in side}

    def run(t, seq):
        for u, v, w in seq:
            move(t + u, t + v, t + w)

    for b in range(27 * special, x, 27):
        move(b + 1, b, z)
        if b + 10 not in senders:
            run(b + 1, T)
        move(b + 15, b + 14, b)
        move(z, b, b + 1)
        if b + 23 not in senders:
            run(b + 14, RIGHT)
        assert z not in pegs and b not in pegs
    private = {}
    for u in fixed | set(side):
        if u in side:
            private[u] = u + 1
        else:
            private[u] = min(w for w in adj[u] - black
                             if w not in pegs and adj[w] & (fixed | set(side)) == {u})
        assert adj[private[u]] & (fixed | set(side)) == {u}
    for u, v in matching:
        move(u, v, private[v])
        if u in side:
            run(u - 9, LEFT_OUT if side[u] else RIGHT_OUT)
    assert all(not (adj[u] & pegs) for u in pegs)
    assert h <= (20 if special else 1) + 18 * regular
    return fixed, set(side)


def verify(row, regular):
    fixed, flexible = play(row, regular, [], None)
    edges = list(combinations(sorted(fixed | flexible), 2))
    totals = set()
    for mask in range(1 << len(edges)):
        extra = [e for i, e in enumerate(edges) if mask >> i & 1]
        matching, used = [], set()
        for u, v in extra:
            if u not in used and v not in used:
                if u in fixed and v in flexible:
                    u, v = v, u
                matching.append((u, v))
                used.update((u, v))
        assert play(row, regular, extra, matching) == (fixed, flexible)
        totals.add(sum(u in flexible for u, v in matching))
    print(row, regular, len(fixed), 1 << len(edges), sorted(totals))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    verify(-1, 3)
    for index in range(len(SPECIAL)):
        verify(index, 1)
