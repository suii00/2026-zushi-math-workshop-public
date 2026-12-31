"""黒点に白黒白黒の腕を二本ずつ付ける構成の検査。外部入力なし。"""

from itertools import combinations

from check_forest_small import bits, exact, operations


def edges(*paths):
    return {frozenset((i, j)) for path in paths for i, j in zip(path, path[1:])}


def arms(b, start):
    return edges(*[[b, *range(i, i + 4)] for i in (start, start + 4)])


def jump(graph, state, i, j, k):
    assert len({i, j, k}) == 3
    assert frozenset((i, j)) in graph and frozenset((j, k)) in graph
    assert {i, j} <= state and k not in state
    return (state - {i, j}) | {k}


def run(graph, state, path):
    for move in path:
        state = jump(graph, state, *move)
    return state


def independent(graph, state):
    return not any(edge <= state for edge in graph)


# 0 は既存の白、1 は既存の黒、2 から 9 が新しい二本。
VACANT = [(3, 2, 1), (5, 4, 3), (6, 1, 2), (2, 3, 4), (8, 7, 6)]
FIRST = [(6, 1, 0), (3, 2, 1), (0, 1, 2), (5, 4, 3), (2, 3, 4), (8, 7, 6)]
AFTER = [(2, 1, 0), (4, 3, 2), (7, 6, 1), (0, 1, 6)]
TWO = [(2, 1, 0), (4, 3, 2), (7, 6, 1), (0, 1, 6), (9, 8, 7),
       (6, 7, 8), (11, 10, 1), (14, 1, 6), (13, 12, 11), (16, 15, 14)]


def ordinary(graph, start):
    paths = [(i, j, k) for e in graph for j in e for i in e - {j}
             for f in graph if f != e and j in f for k in f - {j}]
    todo = [frozenset(start)]
    seen = set(todo)
    for s in todo:
        if independent(graph, s):
            yield s
        for i, j, k in paths:
            if i in s and j in s and k not in s:
                t = (s - {i, j}) | {k}
                if t not in seen:
                    todo.append(t)
                    seen.add(t)


def check_local():
    graph = edges([0, 1]) | arms(1, 2)
    full = set(range(10))
    for state in (full - {1}, full - {0, 1}):
        end = run(graph, state, VACANT)
        assert end == (state & {0}) | {4, 6, 9} and independent(graph, end)
    first = run(graph, full - {0}, FIRST)
    after = run(graph, full - {0, 9}, AFTER)
    assert first == {4, 6, 9} and after == {2, 5, 6, 8}
    assert independent(graph, first) and independent(graph, after)
    graph2 = graph | arms(1, 10)
    second = run(graph2, set(range(1, 18)), TWO)
    assert second == {2, 5, 6, 8, 11, 14, 17} and independent(graph2, second)
    assert list(map(len, (VACANT, FIRST, AFTER, TWO))) == [5, 6, 4, 10]
    # 0 と 1 を空に戻す場合の二つの制約を別々に調べる。
    white = set(range(0, 10, 2))
    best = max(len(s) + len(white & s) for s in ordinary(graph, full - {0})
               if not s & {0, 1})
    pure = max(len(s) for s in ordinary(graph, full - {0, 9})
               if not s & {0, 1} and s <= white)
    print("local", best, pure)
    assert (best, pure) == (5, 2)


# 十三点 A の旧黒 v に一組追加。D の後と C の前の O だけを記す。
INSIDE = {
    1: [(17, 1, 0), (3, 2, 1), (0, 1, 2), (5, 4, 3), (3, 2, 1), (13, 1, 2),
        (7, 6, 5), (10, 9, 4), (4, 5, 6), (12, 11, 10), (15, 14, 13), (19, 18, 17)],
    3: [(2, 1, 0), (17, 3, 2), (5, 4, 3), (3, 2, 1), (0, 1, 2), (7, 6, 5),
        (10, 9, 4), (5, 4, 3), (13, 3, 4), (12, 11, 10), (15, 14, 13), (19, 18, 17)],
    5: [(2, 1, 0), (4, 3, 2), (17, 5, 4), (9, 4, 3), (3, 2, 1), (0, 1, 2),
        (7, 6, 5), (13, 5, 6), (11, 10, 9), (15, 14, 13), (19, 18, 17)],
    7: [(2, 1, 0), (4, 3, 2), (6, 5, 4), (9, 4, 3), (3, 2, 1), (0, 1, 2),
        (8, 7, 6), (11, 10, 9), (14, 13, 7), (17, 7, 8), (16, 15, 14), (19, 18, 17)],
}


def check_inside():
    base = edges(range(9), [4, 9, 10, 11, 12])
    white = set(range(0, 13, 2)) | {13, 15, 17, 19}
    assert set(INSIDE) == {1, 3, 5, 7}
    for v, path in INSIDE.items():
        graph = base | arms(v, 13)
        end = run(graph, set(range(1, 21)), path)
        assert 0 not in end
        end.add(0)
        assert v not in end and independent(graph, end)
        g, s = len(end & white), len(end - white)
        score = 42 + 10 * (g - len(white)) + 5 * s
        assert score >= 7
        print("inside", v, len(path), g, s, score)


# 0 が旧黒。1〜4 のどこかに新根を置く。各列で最初は新根での U。
# A, B は旧根での U, L を橋の O で実現する。R は旧手順の内部区間、
# C は旧根への補給を済ませたことの確認を表す。
ROOT = {
    "U": [
        "U0 321 650 A5 876 567",
        "U1 A1 432 210 501 765",
        "U2 012 650 A5 876 567",
        "U3 123 A1 650 105 876 567",
    ],
    "UL": [
        "U2 A1 R B5 432 123 765",
        "U1 A1 R B5 432 123 765",
        "U2 012 650 A1 R B1 876",
        "U3 123 A1 R B5 765",
    ],
    "UCU": [
        "U0 321 650 A5 876 650 C A5",
        "U1 A1 432 123 650 C A1 876",
        "U2 012 650 A1 210 C A1 876",
        "U3 123 A1 650 C A5 876 567",
    ],
}


def check_root():
    graph = arms(0, 1)
    assert set(ROOT) == {"U", "UL", "UCU"}
    for w, paths in ROOT.items():
        assert len(paths) == 4
        costs = []
        for r, path in enumerate(paths, 1):
            state = set(range(9))
            old = ""
            paid = 0
            for step, token in enumerate(path.split()):
                if token.startswith("U"):
                    v = int(token[1:])
                    assert step == 0 and {v, r} <= state and frozenset((v, r)) in graph
                    state -= {v, r}
                elif token.startswith(("A", "B")):
                    v = int(token[1:])
                    assert 0 in state and v in (1, 5)
                    assert (v in state) == token.startswith("B")
                    old += "U" if token.startswith("A") else "L"
                    state ^= {0, v}
                elif token == "C":
                    assert 0 in state and old == "U"
                    old += "C"
                    continue
                elif token == "R":
                    assert 0 not in state and old == "U"
                    state.add(0)
                    old += "R"
                    continue
                else:
                    state = jump(graph, state, *map(int, token))
                paid += 1
            assert old == ("URL" if w == "UL" else w)
            assert 0 not in state and (r == 1 or r not in state)
            assert independent(graph, state)
            cost = 2 * (paid - w.count("U") - w.count("L")) + len(state & {2, 4, 6, 8})
            assert cost <= (11 if r <= 2 else 12)
            costs.append(cost)
        print("root", w, *costs)


def restricted(graph, moves, root, allowed, empty):
    jump_table, good = moves
    done = {"": {sum(graph)}}
    best = 2 * len(graph)
    for word in ("U", "UL", "UC", "UCU"):
        if word not in allowed and word != "UC":
            continue
        if word == "UC" and "UCU" not in allowed:
            continue
        previous = done[word[:-1]]
        if word.endswith("C"):
            states = {p | root for p in previous if not p & root}
        else:
            states = {p ^ root ^ v for p in previous if p & root for v in bits(graph[root])
                      if bool(v & p) == word.endswith("U")}
        todo = list(states)
        for p in todo:
            if word in allowed and good[p] and (not empty or not p & root):
                h = len(graph) - p.bit_count() + word.count("C") + word.count("L")
                best = min(best, h - word.count("U"))
            for q in jump_table[p]:
                if q not in states:
                    states.add(q)
                    todo.append(q)
        done[word] = states
    return best


def check_boards():
    # 旧黒 0 から一組。追加辺なし、黒辺一本ずつ、全黒辺。
    bases = [
        (edges([0, 9]), {0}),
        (edges([9, 0, 10]), {0}),
        (edges([0, 9, 10, 11, 0]), {0, 10}),
    ]
    for base, old_black in bases:
        core = base | arms(0, 1)
        black = old_black | {2, 4, 6, 8}
        pairs = set(map(frozenset, combinations(black, 2)))
        n = len(set.union(set(), *core))
        extra = [set(), pairs] + [{e} for e in pairs]
        roots = 0
        gaps = [100] * 4
        for subset in extra:
            graph = {1 << i: 0 for i in range(n)}
            for u, v in core | subset:
                graph[1 << u] |= 1 << v
                graph[1 << v] |= 1 << u
            moves = operations(graph)
            for vertex in range(n):
                root = 1 << vertex
                roots += 1
                if 1 <= vertex <= 8:
                    kind = 2 if vertex in (1, 2, 5, 6) else 3
                    cost = restricted(graph, moves, root, {"U"}, vertex not in (1, 5))
                elif vertex in old_black:
                    kind = 1
                    cost = restricted(graph, moves, root, {"U", "UL", "UCU"}, True)
                else:
                    kind = 0
                    cost2 = exact(graph, root, moves)
                    assert cost2 % 2 == 0
                    cost = cost2 // 2
                gap = 2 * n - 10 * (cost - len(black))
                assert gap >= (2, 5, 5, 0)[kind]
                gaps[kind] = min(gaps[kind], gap)
        print("boards", n, len(extra), roots, *gaps)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    check_local()
    check_inside()
    check_root()
    check_boards()
