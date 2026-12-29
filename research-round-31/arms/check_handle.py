"""長い道から一辺ずつ射影し、各段の合法性と収支を直接照合する。"""

from collections import Counter
from itertools import permutations
from random import Random


def length(n):
    f = [0, 1]
    k = 6
    while f[k-5] < n + k:
        f.append(f[-2] + f[-1])
        f.append(f[-2] + f[-1])
        k += 2
    return k


def actions(adj, p):
    yield "C", (), (p,)
    yield "D", (p,), ()
    for y in sorted(adj[p]):
        yield "L", (p,), (y,)
        yield "U", (p, y), ()
    for x, y, z in permutations(adj, 3):
        if x in adj[y] and z in adj[y]:
            yield "O", (x, y), (z,)


def legal(s, move):
    _, a, b = move
    return all(x in s for x in a) and not any(y in s for y in b)


def play(adj, p, rng):
    moves = list(actions(adj, p))
    s = set(adj)
    w, h = [], 0
    while any(adj[x] & s for x in s):
        ok = [m for m in moves if legal(s, m)]
        # 残駒数と有料手数の和を点数以下に保つ。通常跳躍は常に選べる。
        if len(s) + h == len(adj):
            ok = [m for m in ok if m[0] not in ("C", "L")]
        m = rng.choice(ok)
        w.append(m)
        h += int(m[0] != "C")
        s ^= set(m[1] + m[2])
    return w


def project(w, p, a):
    for name, inp, out in w:
        if name == "O":
            if p in out:
                yield "U", (a, inp[0]), ()
            elif p in inp:
                assert inp == (p, a)
                yield "L", (a,), out
            else:
                yield name, inp, out
        elif name == "U":
            yield "D", (a,), ()
        elif name == "L":
            yield "C", (), (a,)


def inspect(adj, p, w):
    ok = set(actions(adj, p))
    s = set(adj)
    for m in w:
        assert m in ok and legal(s, m)
        s ^= set(m[1] + m[2])
    assert all(not (adj[x] & s) for x in s)
    f = Counter(m[0] for m in w)
    h = len(w) - f["C"]
    c = len(adj) - len(s)
    x = f["C"] - f["D"]
    y = f["C"] + f["D"] + f["L"] - f["U"]
    assert c + y - f["D"] == h
    return s, h, c, x, y, min(f["C"], f["D"])


def check(n, edges, rng):
    k = length(n)
    path = [0] + list(range(n, n+k))
    adj = {i: set() for i in range(n+k)}
    for x, y in (*edges, *zip(path, path[1:])):
        adj[x].add(y)
        adj[y].add(x)
    w = play(adj, path[-1], rng)
    s, h, c, x, y, d = inspect(adj, path[-1], w)
    limit = h
    for p, a in zip(path[:0:-1], path[-2::-1]):
        del adj[p]
        adj[a].remove(p)
        w = list(project(w, p, a))
        t, b, v, z, u, r = inspect(adj, a, w)
        assert t == s - {p} and x == u - int(p not in s)
        assert y == z + abs(x) + 2*d
        assert h == c + z + max(x, 0) + d
        s, h, c, x, y, d = t, b, v, z, u, r
    assert x <= 2 and y <= 3 and x-y <= 3 and x+y <= 4
    assert c <= limit - k//2 + 2
    return k


if __name__ == "__main__":
    rng = Random(31)
    for n in (1, 5, 10, 20):
        steps = 0
        for _ in range(100):
            edges = [(i, rng.randrange(i)) for i in range(1, n)]
            edges.extend((i, j) for i in range(n) for j in range(i) if rng.randrange(n) == 0)
            steps += check(n, edges, rng)
        print(n, length(n), steps)
