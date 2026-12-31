"""黒い終駒への一律の加算。十三点の全状態表と大きな木の達成列を検査する。"""

from collections import defaultdict


ARM = [(i - 1, i) for i in range(1, 13) if i != 9] + [(4, 9)]


def small_table():
    adj = [set() for _ in range(13)]
    for i, j in ARM:
        adj[i].add(j)
        adj[j].add(i)
    white = sum(1 << i for i in range(0, 13, 2))
    # 要る駒、要る穴、U-D-L の増分、D-C の増分。有料手だけ。
    ops = [(1 << u | 1 << v, 1 << w, 0, 0)
           for v, ns in enumerate(adj) for u in ns for w in ns - {u}]
    ops.extend(((1, 0, -1, 1), (3, 0, 1, 0), (1, 2, -1, 0)))
    assert len(ops) == 27
    layer = {((1 << 13) - 1, 0, 0)}
    ends = defaultdict(set)
    sizes = []
    for h in range(13):
        # 無料の C は二度続けられない。直前の手と無関係に一度試す。
        layer |= {(p | 1, a, j - 1) for p, a, j in layer if not p & 1}
        sizes.append(len(layer))
        after = set()
        for p, a, j in layer:
            value = h + 13 - (p & white).bit_count()
            if value <= 18 and not any((p >> u) & (p >> v) & 1 for u, v in ARM):
                ends[value, p & 1].add((a, j))
            if h < 12:
                for on, off, da, dj in ops:
                    if p & on == on and not p & off:
                        after.add((p ^ on ^ off, a + da, j + dj))
        layer = after
    assert sorted(ends) == [(17, 0), (17, 1), (18, 0), (18, 1)]
    assert all(a >= 1 and j <= 0 for r in (0, 1) for a, j in ends[17, r])
    assert all(j <= 1 for r in (0, 1) for a, j in ends[18, r])
    assert [(a, r) for r in (0, 1) for a, j in ends[18, r] if j == 1] == [(-1, 1)]
    print("layers", *sizes)
    for key, values in sorted(ends.items()):
        print(*key, sorted(values))


# 各列の最初に、外から R では 0,1 を、S,T では 0 を取り除いておく。
R = [(3, 2, 1), (9, 4, 3), (6, 5, 4), (8, 7, 6), (11, 10, 9), (4, 9, 10)]
S = [(2, 1, 0), (4, 3, 2), (6, 5, 4), (9, 4, 5), (8, 7, 6), (5, 6, 7),
     (11, 10, 9)]
T = [(2, 1, 0), (4, 3, 2), (6, 5, 4), (9, 4, 3), (3, 2, 1), (0, 1, 2),
     (8, 7, 6), (11, 10, 9)]


def replay(k, connected):
    x, z = 0, 1
    edges = {(x, z), (x, 2)}
    black = {x}
    first = 3 if connected else 6
    if not connected:
        black.add(z)
        edges.update({(x, 3), (z, 4), (z, 5)})
    roots = [first + 27 * i for i in range(k)]
    for b in roots:
        edges.add((z, b))
        black.add(b)
        for root in (b + 1, b + 14):
            edges.add((b, root))
            edges.update((root + i, root + j) for i, j in ARM)
            black.update(root + i for i in range(1, 13, 2))
    n = first + 27 * k
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < v < n
        adj[u].add(v)
        adj[v].add(u)
    assert len(edges) == n - 1 and all(min(adj[i]) < i for i in range(1, n))
    assert len(black) == 13 * k + (1 if connected else 2)
    assert all(2 <= len(adj[b] - black) <= (3 if connected else 2) for b in black)
    assert all(u in black or v in black for u, v in edges)
    assert all((u in black) != (v in black) for u, v in edges) == connected
    pegs = set(range(n))
    h = 0

    def move(u, v, w=None):
        nonlocal h
        assert u in pegs and v in pegs and v in adj[u]
        if w is None:
            assert u == x
        else:
            assert w in adj[v] and w not in pegs
            pegs.add(w)
        pegs.remove(u)
        pegs.remove(v)
        h += 1

    def arm(root, sequence):
        for u, v, w in sequence:
            move(root + u, root + v, root + w)

    def prepare(b, sequence):
        move(b + 1, b, z)
        arm(b + 1, sequence)
        move(b + 15, b + 14, b)
        arm(b + 14, R)

    move(x, z)
    for b in roots[3:] if connected else roots:
        prepare(b, T)
        move(z, b, b + 1)
    if connected:
        b, c, d = roots[:3]
        prepare(b, S)
        move(b, z, x)
        move(d + 1, d, z)
        arm(d + 1, S)
        move(x, z)
        prepare(c, S)
        move(c, z, d)
        move(d + 14, d, z)
        arm(d + 14, S)
    assert not any(u in pegs and v in pegs for u, v in edges)
    assert x not in pegs
    assert h == 17 * k + (-1 if connected else 1)
    assert 2 * h + len(pegs & black) == 37 * k + (1 if connected else 2)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    small_table()
    for flag in (True, False):
        count = 0
        for copies in range(3 if flag else 1, 51):
            replay(copies, flag)
            count += 1
        print("connected" if flag else "disconnected", count)
