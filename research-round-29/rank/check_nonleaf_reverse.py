"""非葉の加点を式 (4) の手数で逆向きに求め、C++ の全定数と比較する。"""
from heapq import heappop, heappush
from itertools import permutations
from pathlib import Path
import re

WORDS = ["", "D", "U", "DC", "DD", "DL", "DU", "UC", "UD", "UL",
         "DLC", "UCC", "UCD", "UCL", "UCU", "UCUC", "DUC"]
INF = 1000


def costs(count, leaves):
    size = count + 2 + leaves  # b を除く
    x, p, y, b, z, w = (1 << i for i in range(6))
    vertices = [1 << i for i in range(size + 1)]
    full = sum(vertices)
    sources = [y, z] if count == 2 else [y, z, w]
    edges = [(x, p), (p, y)] + [(b, v) for v in sources]
    edges.extend((p, v) for v in vertices[count + 3:])

    def edge(i, j):
        return (i, j) in edges or (j, i) in edges

    # 逆向きに消す点、戻す点、順向きの有料手数。
    ops = [(x, 0, 0), (0, x, 1), (0, x + p, 1), (p, x, 1)]
    for i, j, h in permutations(vertices, 3):
        if edge(i, j) and edge(j, h):
            ops.append((h, i + j, 1))

    def previous(s, op):
        take, restore, _ = op
        if s & take == take and s & restore == 0:
            return s ^ take ^ restore
        return None

    states = range(full + 1)
    arcs = [[(r, op[2]) for op in ops if (r := previous(s, op)) is not None]
            for s in states]

    def extend(v):
        queue = []
        for s, c in enumerate(v):
            if c < INF:
                heappush(queue, (c, s))
        while queue:
            c, s = heappop(queue)
            if c == v[s]:
                for r, u in arcs[s]:
                    if c + u < v[r]:
                        v[r] = c + u
                        heappush(queue, (c + u, r))

    def value(word, occupied):
        v = [INF] * len(states)
        for s in states:
            if (not occupied and s & b) or any(s & i and s & j for i, j in edges):
                continue
            ns = sum(bool(s & i) for i in sources)
            v[s] = [0, 2, (2 if s & y else 3), 4][ns]
        for left, right in zip([*reversed(word), "-"], ["-", *reversed(word)]):
            # 内側の通常手区間を戻す。両端の b だけを記録し、手数は内側で払う。
            extend(v)
            end = occupied if right == "-" else right != "C"
            start = left in ("C", "-")
            v = [v[(s & ~b) + end * b] if bool(s & b) == start else INF for s in states]
            if left == "-":
                break
            extend(v)
            if left in "UL":
                steps = [(j, b, 1) if left == "U" else (0, b + j, 1) for j in sources]
            else:
                steps = [op for op in ops if op[0] & b or op[1] & b]
            u = [INF] * len(states)
            for s, c in enumerate(v):
                if c < INF:
                    for op in steps:
                        r = previous(s, op)
                        if r is not None:
                            u[r] = min(u[r], c + 1)
            v = u
        extend(v)
        assert v[full] < INF
        return size + 5 * (size - 1 - leaves - v[full] + len(word)
                           + word.count("U") - word.count("L") - 2 * word.count("C"))

    for word in WORDS:
        empty, held = value(word, 0), value(word, 1)
        yield min(empty, held)
        yield empty


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("アサートを有効にしてください。")
    src = Path(__file__).with_name("check_nonleaf.cpp").read_text()
    for name, count in [("two", 2), ("three", 3)]:
        data = src.split("Credits " + name + "[3]={")[1].split("};")[0]
        rows = re.findall(r"\{([^}]+)\}", data)
        assert len(rows) == 3
        for k, row in enumerate(rows):
            target = list(map(int, row.split(",")))
            assert list(costs(count, k)) == target
            print(count, k, len(target), "OK")
