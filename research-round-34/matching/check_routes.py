"""白黒間に複数の木がある場合の追加の切替と原規則の小盤検査。"""

from itertools import combinations, combinations_with_replacement, permutations

from check_arms import edges, independent, jump, ordinary, run
from check_leaf_small import bits, component, exact, operations, restricted
from check_route import switches


def black_points(graph):
    colors = {0: False}
    todo = [0]
    for i in todo:
        for edge in graph:
            if i not in edge:
                continue
            j, = edge - {i}
            if j not in colors:
                colors[j] = not colors[i]
                todo.append(j)
            assert colors[j] != colors[i]
    assert set(colors) == set().union(*graph)
    return {i for i, black in colors.items() if black}


def pure_ends():
    # 五、十、十五点の白根で D、続いて O。白だけの終点で得点 0。
    for n, graph in (
        (5, edges(range(5))),
        (10, edges(range(7), (3, 7, 8, 9))),
        (15, edges(range(9), (5, 9, 10, 11), (3, 12, 13, 14))),
    ):
        black = black_points(graph)
        assert any(not p & black and 2 * n + 10 * (len(p) + len(black) - n) == 0
                   for p in ordinary(graph, set(range(1, n))))
        print("white", n)


def crossing(graph, state, t, dest, role):
    assert t in state
    if role == "R":
        return state
    assert role in ("O", "I")
    step = (t, 90, 91) if role == "O" else (90, t, dest)
    return jump(graph | edges(step), state | {90}, *step) - {91}


def joined(size, word, role):
    # 点 80 は第2の枝の白根。80 を除去した後の内部列は pure_ends で検査。
    graph = edges(range(9)) if size == 5 else edges(range(11), (7, 11, 12, 13))
    black = black_points(graph)
    full = set().union(*graph)
    graph |= edges((3, 80))
    if word == "DC":
        assert size == 5
        before = [] if role == "O" else [
            (2, 1, 0), (80, 3, 2), (5, 4, 3), (3, 2, 1), (0, 1, 2)]
        state = run(graph, (full | {80}) - {0}, before)
        assert 0 not in state
        state.add(0)
        if role != "O":
            state = jump(graph, state, 7, 6, 5)
        after = [(3, 4, 5), (1, 2, 3), (80, 3, 2), (6, 5, 4), (8, 7, 6)]
    else:
        assert word == "U"
        state = (full | {80}) - {0, 1}
        if role != "O":
            state = run(graph, state, [(3, 2, 1), (5, 4, 3), (80, 3, 2), (2, 1, 0), (7, 6, 5)])
            if size == 10:
                state = run(graph, state, [(9, 8, 7), (11, 7, 8), (13, 12, 11)])
        after = [(7, 6, 5), (4, 5, 6), (80, 3, 4)]
        if size == 10:
            after += [(9, 8, 7), (6, 7, 8), (12, 11, 7), (8, 7, 6)]
    state = crossing(graph, state, 5, 4, role)
    if role == "O":
        state = run(graph, state, after)
    assert state <= full and independent(graph, state)
    assert (state & black) == ({5} if role == "R" else set())
    score = 2 * len(full) + 10 * (len(state) + len(black) - len(full))
    target = 8 if word == "DC" else -2
    assert score >= target
    if role == "R":
        assert score == target


def double(role):
    # 9, 25 は旧部分の根。15, 31 はそれぞれの最初の U の相手。
    graph = edges(range(15), [3, *range(20, 31)])
    black = black_points(graph)
    full = set().union(*graph)
    assert len(full) == 26
    graph |= edges((15, 9), (31, 25))
    path = [(2, 1, 0), (4, 3, 2), (6, 5, 4), (8, 7, 6), (15, 9, 8)]
    if role == "O":
        path += [(21, 20, 3), (4, 3, 20), (23, 22, 21), (25, 24, 23), (27, 26, 25),
                 (29, 28, 27), (20, 21, 22), (22, 23, 24), (31, 25, 26), (26, 27, 28)]
    else:
        path += [(11, 10, 9), (9, 8, 7), (7, 6, 5), (5, 4, 3), (20, 3, 4),
                 (13, 12, 11), (22, 21, 20), (24, 23, 22), (31, 25, 24),
                 (27, 26, 25), (29, 28, 27), (24, 25, 26), (26, 27, 28)]
    state = run(graph, (full | {15, 31}) - {0}, path)
    assert state <= full and not state & {9, 25}
    state = crossing(graph, state, 11, 12, role)
    if role == "O":
        state = run(graph, state, [(13, 12, 11), (10, 11, 12)])
    assert independent(graph, state)
    assert state & black == ({11} if role == "R" else set())
    assert len(state) == 9
    assert 2 * len(full) + 10 * (len(state) + len(black) - len(full)) == 2


def local():
    switches(2, 4, 4, "D", 2, (5, 7))
    pure_ends()
    for role in "OIR":
        joined(5, "U", role)
        joined(5, "DC", role)
        joined(10, "U", role)
        double(role)
    print("roles", 12)


def cases(n):
    # 二つ以上の成分をもち、同じ木に印が二つ以上ある例。
    for k in range(3, (n - 4) // 2 + 1):
        black = list(bits((1 << k) - 1))
        white = [1 << i for i in range(k, n)]
        for rows in combinations_with_replacement(range(1, 1 << k), n - k):
            if sum(row.bit_count() for row in rows) > n - 2:
                continue
            base = {b: 0 for b in black}
            for w, row in zip(white, rows, strict=True):
                base[w] = row
                for b in bits(row):
                    base[b] |= w
            if min(base[b].bit_count() for b in black) < 2:
                continue
            high = sum(b for b in black if base[b].bit_count() >= 3)
            if high.bit_count() < 2:
                continue
            rest = sum(base)
            many = False
            while rest:
                part = component(base, rest & -rest)
                if sum(base[v].bit_count() for v in bits(part)) != 2 * (part.bit_count() - 1):
                    break
                many |= (part & high).bit_count() >= 2
                rest ^= part
            if rest or not many:
                continue
            # この点数では印は高々二つ、または同じ木に黒点が二つだけ。
            assert high.bit_count() <= 2 or k == 3

            def rename(order):
                perm = dict(zip(black, order, strict=True))
                return tuple(sorted(sum(perm[b] for b in bits(row)) for row in rows))

            if any(rename(order) < rows for order in permutations(black)):
                continue
            extra = list(combinations(black, 2))
            for mask in range(1 << len(extra)):
                graph = base.copy()
                for i, (u, v) in enumerate(extra):
                    if mask >> i & 1:
                        graph[u] |= v
                        graph[v] |= u
                if component(graph, 1) == sum(graph):
                    yield graph, black


def check():
    local()
    observed = [[100] * 3 for _ in range(2)]
    empty = 100
    for n in range(10, 13):
        boards = roots = 0
        for graph, black in cases(n):
            boards += 1
            moves = operations(graph)
            for root in graph:
                roots += 1
                kind = int(root in black)
                if kind:
                    empty = min(empty, n - 5 * (restricted(graph, root, moves) - len(black)))
                    assert empty >= 2
                for j, s in enumerate((0, 1, -1)):
                    cost = exact(graph, root, moves, direction=s)
                    assert cost % 2 == 0
                    bound = n - 5 * (cost // 2 - len(black))
                    assert bound >= ((0, 3, 3), (2, 4, 8))[kind][j]
                    observed[kind][j] = min(observed[kind][j], bound)
        print(n, boards, roots)
    print("min", *observed, "black empty", empty)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    check()
