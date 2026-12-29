"""多点接続での局所手順からの復元を、全盤の探索と比較する。"""

from itertools import combinations, permutations

ROOT = 1


def instances(n):
    points = tuple(1 << k for k in range(n))
    pairs = tuple(combinations(points, 2))
    for code in range(1 << len(pairs)):
        edges = {i | j for k, (i, j) in enumerate(pairs) if code >> k & 1}
        reached = ROOT
        for _ in points:
            for e in edges:
                if e & reached:
                    reached |= e
        if reached == sum(points):
            yield points, edges


def whole(points, edges, limit):
    """元の五操作で状態 (配置, h, P, U, L, D) を全て残す。"""
    full = sum(points)
    paid = [(ROOT, 0, -1, 0, 0)]
    for x in points[1:]:
        if ROOT | x in edges:
            paid.extend([(ROOT, x, 0, 0, 1), (ROOT | x, 0, 0, 1, 0)])
    for x, y, z in permutations(points, 3):
        if x | y in edges and y | z in edges:
            paid.append((x | y, z, 0, 0, 0))
    layer = {(full, 0, 0, 0, 0)}
    seen = set()
    for h in range(limit + 1):
        layer |= {(s | ROOT, w + 1, u, moves_l, r) for s, w, u, moves_l, r in layer if not s & ROOT}
        seen.update((s, h, w, u, moves_l, r) for s, w, u, moves_l, r in layer)
        if h != limit:
            layer = {(s ^ i ^ o, w + d, u + du, moves_l + dl, r - d)
                     for s, w, u, moves_l, r in layer for i, o, d, du, dl in paid
                     if s & i == i and not s & o}
    return seen


def local(points, edges, limit):
    """根を削除した盤で、全手数、q, e, D, C、最後の境界手を残す。"""
    rest = points[1:]
    ports = [i for i in rest if ROOT | i in edges]
    moves = []
    for x, y, z in permutations(rest, 3):
        if x | y in edges and y | z in edges:
            moves.append((x | y, z, "O"))
    for x in ports:
        moves.extend([(0, x, "C"), (x, 0, "D")])
        for y in rest:
            if x | y in edges:
                moves.extend([(x | y, 0, "U"), (x, y, "L")])
            elif x != y and y in ports:
                moves.append((x, y, "L"))
    layer = {(sum(rest), 0, 0, 0, 0, "-")}
    seen = set()
    j = 10**6
    for cost in range(limit + 1):
        for s, q, e, d, c, last in layer:
            term = not any(s & x == x for x in edges)
            basic = max(cost, cost + q - e)
            if term:
                j = min(j, basic)
            for empty in [0, 1]:
                de = int(empty and last in ("C", "D", "L"))
                dd = int(de and last == "D")
                r = (empty - de) + max(0, q - e + de,
                                       int(q > 0 and d == dd))
                h = cost + r
                p = e - q - empty
                target = s if empty else s | ROOT
                for k in range(h, limit + 1):
                    seen.add((target, k, p, d, c, r + k - h))
        if cost != limit:
            layer = {(s ^ i ^ o, q + (t == "U"), e + (t in ("C", "D", "L")),
                      d + (t == "D"), c + (t == "C"), t if t != "O" else last)
                     for s, q, e, d, c, last in layer for i, o, t in moves
                     if s & i == i and not s & o}
    return seen, j


def run():
    for n in range(1, 6):
        cases = total = 0
        gaps = [0, 0, 0]
        leaf = [0, 0]
        for points, edges in instances(n):
            length = n + 1
            direct = whole(points, edges, length)
            predicted, j = local(points, edges, length)
            assert direct == predicted
            m = min(h for s, h, w, u, moves_l, r in direct if not any(s & e == e for e in edges))
            assert 0 <= m - j <= 2
            gaps[m - j] += 1
            if sum(bool(e & ROOT) for e in edges) == 1:
                assert m <= j + 1
                leaf[m - j] += 1
            cases += 1
            total += len(direct)
        print(n, cases, total, gaps, leaf)


if __name__ == "__main__":
    run()
