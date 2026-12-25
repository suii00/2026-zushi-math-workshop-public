"""Problem 13. Local checks and head moves for the family in FansFull.md.

This is a cross-check, not a bound on the number of branches or arms.
"""
from itertools import product


def require(ok):
    if not ok:
        raise ValueError("failed head check")


def edges(m):
    # A branch has the order x,y,(a,b,c),...
    yield 0, 1
    for a in range(2, 2 + 3*m, 3):
        yield 1, a
        yield a, a+1
        yield a+1, a+2


def jumps(m):
    arcs = set(edges(m)) | {(b, a) for a, b in edges(m)}
    for i, j in arcs:
        for a, b in arcs:
            if a == j and i != b:
                yield i, j, b


def potential(s, marked):
    x, y = s[:2]
    arms = s[2:]
    total = y
    for a, b, c in zip(arms[::3], arms[1::3], arms[2::3]):
        w = 2*c + 2*a + 2*b*(1-c) - a*b
        if marked and (a, b, c) in ((1, 0, 0), (0, 1, 1), (1, 0, 1)):
            w -= 1
        total += w - 3
    if marked:
        return x - 1 + (total+1)//2 - int(y and all(arms))
    return 2*x - 1 + 2*(total//2) - int(x and y and all(arms))


def check_branch(m):
    n = 3*m + 2
    triples = list(jumps(m))
    for marked in (0, 1):
        p = {s: potential(s, marked) for s in product((0, 1), repeat=n)}
        full = (1,)*n
        require(p[full] == 0 and p[(0,) + full[1:]] == -1)
        moves = finals = 0
        for s, value in p.items():
            x, y = s[:2]
            if y == marked and all(not (s[i] and s[j]) for i, j in edges(m)):
                finals += 1
                require(value >= 2*sum(s) - 3*m - 1)
            if x:
                require(p[(0, 1-y) + s[2:]] - value <= 1-2*y)
            else:
                require(1 <= p[(1,) + s[1:]] - value <= 2)
            for i, j, k in triples:
                if s[i] and s[j] and not s[k]:
                    t = list(s)
                    t[i] = t[j] = 0
                    t[k] = 1
                    moves += 1
                    require(p[tuple(t)] <= value)
        print("arms", m, "final y", marked, "states", len(p), "internal", moves,
              "finals", finals)


def compositions(parts, excess):
    if parts == 1:
        yield (2 + 2*excess,)
        return
    for first in range(excess + 1):
        for rest in compositions(parts-1, excess-first):
            yield (2 + 2*first,) + rest


def replay(ms, mode, direct=0):
    # Mode 1 or 2 counts requests from the path. Mode 3 also allows
    # supplies through the edge to q before its deletion.
    arcs = set()
    pegs = set()
    starts = []
    first = 1
    for m in ms:
        starts.append(first)
        for a, b in edges(m):
            arcs.add((a+first, b+first))
        arcs.add((0, first))
        first += 3*m + 2
    short = list(range(first, first + 3*direct, 3))
    for a in short:
        arcs.update(((0, a), (a, a+1), (a+1, a+2)))
    first += 3*direct
    pegs.update(range(1, first))
    arcs |= {(v, u) for u, v in arcs}
    requests = []

    def jump(i, j, k):
        require((i, j) in arcs and (j, k) in arcs)
        require(i in pegs and j in pegs and k not in pegs)
        pegs.remove(i)
        pegs.remove(j)
        pegs.add(k)

    def supply(x):
        require(0 in pegs and x not in pegs and (0, x) in arcs)
        requests.append("S")
        pegs.remove(0)
        pegs.add(x)

    def pair(x, j):
        y, a = x+1, x+2+3*j
        jump(a+1, a, y)
        jump(a+3, y, a)
        jump(a+5, a+4, a+3)

    if mode == 3:
        for x, m in zip(starts, ms):
            jump(x+1, x, 0)
            supply(x)
            for a in range(x+2, x+2+3*m, 3):
                jump(a+1, a, x+1)
                jump(x, x+1, a)
                require(0 not in pegs)
                pegs.add(0)
                requests.append("F")
                supply(x)
        for a in short:
            jump(a+1, a, 0)
            supply(a)
        require(requests.count("F") == sum(ms))
        require(requests.count("S") == len(ms)+sum(ms)+direct)
    else:
        if direct % 2:
            x, a = starts[-1], short[-1]
            jump(x+1, x, 0)
            jump(a, 0, x)
            jump(a+2, a+1, a)
            for j in range(0, ms[-1], 2):
                pair(x, j)
        for i in range(0, direct-1, 2):
            a, b = short[i:i+2]
            jump(a+1, a, 0)
            jump(b, 0, a)
            jump(b+2, b+1, b)
        for i in range(2, len(ms)-1, 2):
            x, w = starts[i:i+2]
            jump(x+1, x, 0)
            jump(w, 0, x)
            jump(w+2, w+1, w)
            jump(w+4, w+3, w+2)
            jump(w+6, w+5, w+1)
            jump(w+1, w+2, w+3)
            for j in range(0, ms[i], 2):
                pair(x, j)
            for j in range(2, ms[i+1], 2):
                pair(w, j)
        x, w = starts[:2]
        jump(x+1, x, 0)
        pair(x, 0)
        if mode == 1:
            jump(w, 0, x)
            jump(w+2, w+1, w)
            jump(w+4, w+3, w+2)
            jump(w+6, w+5, w+1)
            jump(w+1, w, 0)
        else:
            supply(x)
            jump(w+1, w, 0)
            pair(w, 0)
        supply(w)
        for x, m in zip(starts[:2], ms[:2]):
            for j in range(2, m, 2):
                pair(x, j)
        require(requests == ["S"]*mode)
    require(0 not in pegs and all(i not in pegs or j not in pegs for i, j in arcs))
    goal = len(ms) + 2*(sum(ms)+direct)
    loss = (sum(ms)+len(ms)+direct)//2
    require(len(pegs) == (goal if mode == 3 else goal-loss+mode-1))


if __name__ == "__main__":
    for m in (2, 4):
        check_branch(m)
    count = 0
    for k in range(3, 15):
        d = 2*(k//3)
        for ms in compositions(d, k % 3):
            require(sum(ms) == 2*k-d)
            for mode in (1, 2, 3):
                replay(ms, mode)
                count += 1
        d = (2*k)//3
        s = 2*k-3*d
        require(1+8*d+3*s == (16*k+2)//3+1)
        for mode in (1, 2, 3):
            replay((2,)*d, mode, s)
            count += 1
    print("replays", count)
