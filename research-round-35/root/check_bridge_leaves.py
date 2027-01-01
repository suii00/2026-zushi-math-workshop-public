"""問題13。橋になる組での手順と、小さな元の盤での下界を検査する。"""

from itertools import product

from check_insertions import original


def moves(p, b, t, k):
    """p,b,t の初期占有と子の数 k に対する跳躍。子 i は a_i,u_i の順。"""
    assert not (p and b) and k >= 1
    if k == 1:
        return {(0, 1): ["uab", "tba"], (1, 1): ["tbp", "uab", "pbt"],
                (0, 0): ["uab"], (1, 0): ["abt"]}[b, t]
    if k == 2 and b:
        return ["abp", "zcb", "pbc" if t else "pbt"]
    a = list("acdfghij")
    u = list("uzvwxykl")
    word = []
    start = 0
    if b:
        word.extend(moves(p, b, t, 1))
        start = 1
    while start < k:
        assert k - start >= 2
        i, j = start, start + 1
        word.extend([u[i] + a[i] + "b", a[j] + "b" + a[i]])
        if k - start == 3:
            word.extend([u[j + 1] + a[j + 1] + "b", a[i] + "b" + a[j + 1]])
            start += 3
        else:
            start += 2
    return word


def local():
    count = 0
    for k in range(1, 9):
        branches = list(zip("acdfghij"[:k], "uzvwxykl"[:k]))
        edges = [("p", "b"), ("b", "t")] + branches + [("b", a) for a, _ in branches]
        for p, b, t in product(range(2), repeat=3):
            if p and b:
                continue
            pegs = {v: 1 for pair in branches for v in pair}
            pegs.update(p=p, b=b, t=t)
            for i, j, r in moves(p, b, t, k):
                assert len({i, j, r}) == 3
                for x, y in [(i, j), (j, r)]:
                    assert (x, y) in edges or (y, x) in edges
                assert (pegs[i], pegs[j], pegs[r]) == (1, 1, 0)
                pegs[i], pegs[j], pegs[r] = 0, 0, 1
            assert pegs["p"] == p and pegs["t"] >= b
            assert pegs["b"] + pegs["t"] <= 1
            assert all(pegs[a] + pegs[u] <= 1 for a, u in branches)
            count += 1
    return count


def cycles(lengths, bridges, extra=False):
    """閉路番号、閉路上の位置の対で橋の接点を与える。"""
    n, edges, offset = 0, [], []
    for size in lengths:
        offset.append(n)
        edges.extend((n + j, n + (j + 1) % size) for j in range(size))
        n += size
    centers = []
    leaves = []
    for links in bridges:
        centers.append(n)
        leaves.extend((n + 1, n + 2))
        edges.extend([(n, n + 1), (n, n + 2)])
        for i, j in links:
            assert 0 <= i < len(lengths) and 0 <= j < lengths[i]
            edges.append((n, offset[i] + j))
        n += 3
    if extra:
        edges.append(tuple(centers))
        edges.extend((b, t) for b in centers for t in leaves if (b, t) not in edges)
    return n, edges


def boards():
    # α(G) + Δ − 1 に加える数も例ごとに指定する。
    data = [
        ((3, 3), [[(0, 0), (1, 0)]], False, 2),
        ((3, 5), [[(0, 0), (1, 0)]], False, 1),
        ((3, 3, 3), [[(0, 0), (1, 0), (2, 0)]], False, 3),
        ((3, 3, 3, 3), [[(0, 0), (1, 0), (2, 0), (3, 0)]], False, 4),
        ((3, 3, 3), [[(0, 0), (1, 0)], [(1, 1), (2, 0)]], False, 2),
        ((3, 3, 3), [[(0, 0), (1, 0)], [(1, 1), (2, 0)]], True, 2),
    ]
    roots = 0
    for sizes, links, extra, gain in data:
        n, edges = cycles(sizes, links, extra)
        alpha = 2 * len(links) + sum(m // 2 for m in sizes)
        original(n, edges, alpha + len(links) - 1 + gain)
        roots += n
    return len(data), roots


if __name__ == "__main__":
    print("local", local())
    print("boards and roots", *boards())
