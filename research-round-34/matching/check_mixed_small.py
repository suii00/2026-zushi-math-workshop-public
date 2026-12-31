"""四閉路の局所列と、木と閉路が混在する十点以下の全対象を確認する。"""

from itertools import combinations

from check_forest_small import bits, exact, operations, restricted


# 四閉路 0,1,2,3 の 0 が黒根。根操作は一文字、または操作と相手。
C4 = {
    "D": "D 230 103",
    "U": "U3 123",
    "DC": "D 210 301 C 103",
    "DD": "D 210 D",
    "DL": "D 230 L3",
    "UC": "U1 321 C 103",
    "UL": "U1 230 L3",
    "DLC": "D 230 L3 C 032 123",
    "UCC": "U3 123 C 301 C 103",
    "UCD": "U3 123 C D",
    "UCL": "U3 123 C L1",
}


def local():
    for word, actions in C4.items():
        actual = ""
        pegs = set(range(4))
        for step in actions.split():
            if len(step) == 3:
                a, b, c = map(int, step)
                assert len({a, b, c}) == 3
                assert (a - b) % 2 and (b - c) % 2
                assert {a, b} <= pegs and c not in pegs
                pegs.difference_update((a, b))
                pegs.add(c)
                continue
            actual += step[0]
            if step == "C":
                assert 0 not in pegs
                pegs.add(0)
                continue
            pegs.remove(0)
            if step == "D":
                continue
            assert len(step) == 2 and step[1] in "13"
            v = int(step[1])
            if step[0] == "U":
                pegs.remove(v)
            else:
                assert step[0] == "L" and v not in pegs
                pegs.add(v)
        assert actual == word and pegs <= {1, 3}
        assert len(pegs) == (2 if word in ("DL", "UCL") else 1)
    print("square", len(C4))


def cases():
    # 各黒の隣の白二点を一本の辺で表す。最初の成分が閉路。
    path1 = [(0, 1)]
    path2 = path1 + [(1, 2)]
    cycle2 = path1 * 2
    cycle3 = path2 + [(2, 0)]
    for parts in ((cycle2, path1), (cycle2, path2), (cycle3, path1),
                  (cycle2, path1, path1)):
        k = sum(map(len, parts))
        n = 2 * k + len(parts) - 1
        black = [1 << i for i in range(k)]
        cycle = set(black[:len(parts[0])])
        base = {1 << i: 0 for i in range(n)}
        start = k
        pos = 0
        for j, part in enumerate(parts):
            for edge in part:
                u = black[pos]
                for i in edge:
                    v = 1 << (start + i)
                    if not j:
                        cycle.add(v)
                    base[u] |= v
                    base[v] |= u
                pos += 1
            start += len(part) + int(j > 0)
        assert pos == k and start == n
        edges = list(combinations(black, 2))
        for mask in range(1 << len(edges)):
            graph = base.copy()
            for j, (u, v) in enumerate(edges):
                if mask >> j & 1:
                    graph[u] |= v
                    graph[v] |= u
            reached, rest = 0, 1
            while rest:
                u = rest & -rest
                reached |= u
                rest = (rest | graph[u]) & ~reached
            if reached.bit_count() == n:
                yield graph, black, cycle


def check():
    rows = [[0] + [100] * 4 for _ in range(4)]
    count = {}
    for graph, black, cycle in cases():
        n, k = len(graph), len(black)
        count[n] = count.get(n, 0) + 1
        moves = operations(graph)
        for root in graph:
            row = rows[2 * int(root in cycle) + int(root in black)]
            row[0] += 1
            for j, s in enumerate((0, 1, -1), 1):
                cost = exact(graph, root, moves, direction=s)
                assert cost % 2 == 0
                row[j] = min(row[j], n - 5 * (cost // 2 - k))
            if root in black:
                h = restricted(graph, root, moves)
                row[4] = min(row[4], n - 5 * (h - k))
    print("boards", count)
    bounds = [(1, 3, 2), (2, 5, 8, 2), (4, 6, 13), (4, 4, 9, 3)]
    for row, bound in zip(rows, bounds):
        assert row[0] and all(x >= y for x, y in zip(row[1:], bound))
        print(*row[:1 + len(bound)])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    local()
    check()
