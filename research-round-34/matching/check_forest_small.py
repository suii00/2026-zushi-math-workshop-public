"""白黒間の森が非連結で十点以下の場合を、駒配置から直接検査する。"""

from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "research-round-33" / "counts"))
from check_middle_small import bits, operations, exact


def cases():
    # 長さ 2,4,6 の道と、三本の長さ二の枝を持つ木。辺は細分前。
    a = [(0, 1)]
    b = a + [(1, 2)]
    c = b + [(2, 3)]
    d = b + [(1, 3)]
    for parts in [(a, a), (a, b), (a, a, a), (a, c), (a, d), (b, b)]:
        k = sum(map(len, parts))
        n = 2 * k + len(parts)
        black = [1 << i for i in range(k)]
        base = {1 << i: 0 for i in range(n)}
        pos = 0
        start = k
        for part in parts:
            for i, j in part:
                u = black[pos]
                for index in (i, j):
                    v = 1 << (start + index)
                    base[u] |= v
                    base[v] |= u
                pos += 1
            start += len(part) + 1
        assert start == n and pos == k
        edges = list(combinations(black, 2))
        for mask in range(1 << len(edges)):
            graph = base.copy()
            for e, (u, v) in enumerate(edges):
                if mask >> e & 1:
                    graph[u] |= v
                    graph[v] |= u
            reached, rest = 0, 1
            while rest:
                u = rest & -rest
                reached |= u
                rest = (rest | graph[u]) & ~reached
            if reached.bit_count() == n:
                yield graph, black


def restricted(graph, root, moves):
    jump, independent = moves
    possible = {sum(graph)}
    best = len(graph) + 1
    for step in "UCU":
        if step == "U":
            possible = {p ^ root ^ v for p in possible if p & root
                        for v in bits(graph[root] & p)}
        else:
            possible = {p | root for p in possible if not p & root}
        todo = list(possible)
        for p in todo:
            if step == "U" and not p & root and independent[p]:
                best = min(best, len(graph) - p.bit_count() - 1)
            for q in jump[p]:
                if q not in possible:
                    possible.add(q)
                    todo.append(q)
    return best


def check():
    count = {}
    for graph, black in cases():
        n, k = len(graph), len(black)
        row = count.setdefault(n, [0, 0] + [100] * 7)
        row[0] += 1
        moves = operations(graph)
        for root in graph:
            row[1] += 1
            for step, direction in enumerate((0, 1, -1)):
                index = 2 + 2 * step + int(root in black)
                cost = exact(graph, root, moves, direction=direction)
                assert cost % 2 == 0
                row[index] = min(row[index], n - 5 * (cost // 2 - k))
            if root in black:
                h = restricted(graph, root, moves)
                row[8] = min(row[8], n - 5 * (h - k))
    for n, row in sorted(count.items()):
        assert all(x >= y for x, y in zip(row[2:], (1, 2, 3, 5, 4, 8, 2)))
        print(n, *row)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    check()
