"""白点で接する偶閉路の局所列と、小さい盤で元の根操作を検査。"""

from itertools import combinations

from check_arms import bits, edges, exact, independent, jump, operations, run


def inactive(t):
    n = 2 * t
    graph = edges([*range(n), 0, n])
    path = [(i, i - 1, i - 2) for i in range(2, n, 2)] + [(0, n - 1, n - 2)]
    assert len(path) == t and run(graph, set(range(1, n)), path) == set(range(2, n, 2))
    extra = [(1, 0, n), (n - 2, n - 1, 0), (n, 0, n - 1)]
    extra += [(i, i + 1, i + 2) for i in range(n - 4, 0, -2)]
    extra.append((n - 2, n - 1, 0))
    assert len(extra) == t + 2
    assert run(graph, set(range(n)), extra) == {0, *range(4, n - 2, 2)}


# 各行は旧語、局所の手、補修前に残す新頂点、六点での増分。
A = [
    ("D", "234 012 D", {2, 4}, 30),
    ("U*", "U5 210 501", {1, 3}, 20),
    ("UL", "U5 210 501 R L1", {3}, 15),
]
B = [
    ("U*", "012 450 U5", {2, 5}, 25),
    ("DL", "012 D R L5", {2, 4}, 30),
]


def active(d, e):
    n = d + e
    graph = edges([*range(n), 0])
    black = set(range(1, n, 2))
    # 長弧で根から白穴を、短弧で根から黒穴を 0 の方に移す。
    a = d - (d % 2)
    b = a + 1
    r = 4 if e <= 2 else 2
    s = 5 - r
    f, g = (a - r) // 2, (n - b - s) // 2
    assert f >= g >= 0 and f + g == n // 2 - 3
    assert d in (a, b) and frozenset((a, b)) in graph
    state = set(range(n)) - {a, b}
    path = [(i - 2, i - 1, i) for i in range(a, r, -2)]
    path += [(i + 2, i + 1, i) for i in range(b, n - s, 2)]
    assert len(path) == f + g
    state = run(graph, state, path)
    paid = 1 + len(path)
    if g:
        assert {a, b} <= state
        state -= {a, b}
        paid += 1
    labels = [*range(r + 1), *range(n - s, n)]
    assert state.intersection(labels) == set(labels) - {r, n - s}
    entries = A if r == 4 else B
    for word, moves, end, credit in entries:
        p = state.copy()
        total = paid
        seen = ""
        for token in moves.split():
            if token == "R":
                assert seen in ("D", "U") and 0 not in p
                p.add(0)
                seen += "R"
                continue
            if token == "D":
                assert not seen and 0 not in p
                seen += token
                continue
            if token.startswith(("U", "L")):
                v = labels[int(token[1])]
                assert frozenset((0, v)) in graph and 0 in p
                assert (v in p) == token.startswith("L")
                p ^= {0, v}
                seen += token[0]
            else:
                p = jump(graph, p, *(labels[int(j)] for j in token))
            total += 1
        assert seen.replace("R", "") == word.rstrip("*") and seen.count("R") == word.count("L")
        assert p.intersection(labels) == {labels[i] for i in end}
        assert 0 not in p and independent(graph, p)
        assert word.endswith("*") or independent(graph, p | {0})
        assert black - p and (not d % 2 or d not in p)
        # 新しい黒の終駒を全て新しい白へマッチできることも直接確かめる。
        cut = min(black - p)
        images = {v + 1 if v < cut else v - 1 for v in black & p}
        assert len(images) == len(black & p) and 0 not in images and not images & p
        delta = 2 * (n - 1) + 5 * n + 10 * (word.count("D") + 2 * word.count("U"))
        delta -= 10 * total + 5 * len(black & p)
        assert delta == credit + 4 * f - g - 10 - 5 * bool(g)
    return len(entries)


def restrict(graph, moves, root, other, empty):
    # 新根で同じ辺を使う U, UU に限る。各文字の後で O による閉包を取る。
    jumps, good = moves
    assert graph[root] & other
    states = {sum(graph)}
    best = 2 * len(graph)
    for cost in (1, 2):
        states = {p ^ root ^ other for p in states if p & root and p & other}
        todo = list(states)
        for p in todo:
            if good[p] and (not empty or not p & root):
                best = min(best, len(graph) - p.bit_count() - cost)
            for q in jumps[p]:
                if q not in states:
                    states.add(q)
                    todo.append(q)
    return best


def boards():
    # 白から始まる道の白 2 に、一個または二個の六閉路を付ける。
    for size, count in [(4, 1), (5, 1), (4, 2), (5, 2)]:
        n = size + 5 * count
        base = edges(range(size))
        black = set(range(1, size, 2))
        for a in range(size, n, 5):
            base |= edges([2, *range(a, a + 5), 2])
            black.update({a, a + 2, a + 4})
        pairs = set(map(frozenset, combinations(black, 2)))
        choices = [set(), pairs]
        if count == 1:
            choices += [{e} for e in pairs]
        low = [100, 100, 100]
        for extra in choices:
            graph = {1 << i: 0 for i in range(n)}
            for u, v in base | extra:
                graph[1 << u] |= 1 << v
                graph[1 << v] |= 1 << u
            moves = operations(graph)
            tau = n - max(p.bit_count() for p, good in enumerate(moves[1]) if good)
            for v in range(n):
                root = 1 << v
                if v < size:
                    h2 = exact(graph, root, moves)
                    assert h2 % 2 == 0
                    h, kind = h2 // 2, 0
                else:
                    h = min(restrict(graph, moves, root, w, v in black)
                            for w in bits(graph[root]))
                    kind = 1 if v in black else 2
                gap = n - 5 * (h - tau)
                assert gap >= 1
                low[kind] = min(low[kind], gap)
        print("boards", n, len(choices), n * len(choices), *low)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    checks = 0
    for t in range(3, 51):
        inactive(t)
        for e in range(1, t + 1):
            checks += active(2 * t - e, e)
    print("local", checks)
    boards()
