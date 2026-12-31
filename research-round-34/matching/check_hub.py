"""七点と十五点での切替、白次数二を超える黒点を含む小さい盤を検査する。"""

from itertools import combinations, combinations_with_replacement, permutations, product

from check_arms import edges, independent, jump, ordinary, run
from check_leaf_small import bits, component, exact, operations, restricted


# O は外への始点、I は着地先の穴を供給する中点、R は未被覆点。
PREFIX = [(2, 1, 0), (4, 3, 2), (6, 5, 4)]
FOUR = PREFIX + [(8, 7, 6)]
NORMAL = FOUR + [(11, 6, 7), (10, 9, 8), (7, 8, 9), (13, 12, 11)]
TAIL = [(13, 12, 11), (6, 11, 12)]
SPECIAL = {
    "OR": (PREFIX, [(7, 8, 9), (10, 9, 8), (12, 11, 6), (14, 13, 12)]),
    "RO": (FOUR, [(10, 9, 8)] + TAIL),
    "OO": (FOUR, TAIL),
    "OI": (PREFIX, [(7, 6, 11), (12, 11, 6), (14, 13, 12)]),
    "IO": (FOUR, TAIL),
}


def sample(n, roles, internal=False, reverse=False):
    if n == 7:
        graph = edges(range(5), [2, 5, 6])
        sites = {3: 4}
        pre, after = ([(2, 1, 0)], [(6, 5, 2)]) if roles == "O" else (
            [(2, 1, 0), (4, 3, 2), (5, 2, 3)], [])
        normal = {0, 3, 6}
        limit = 3
    else:
        assert n == 15
        graph = edges(range(11), [6, 11, 12, 13, 14])
        sites = {9: 8, 11: 6}
        pre, after = SPECIAL.get(roles, (NORMAL, []))
        normal = {0, 2, 4, 9, 11, 14}
        limit = 8
    state = run(graph, set(range(1, n)), pre)
    assert 0 in state and set(sites) <= state
    if "O" not in roles:
        assert state == normal
    assert len(pre) + roles.count("O") + len(after) <= limit
    # 役ごとに外の黒点と白い穴を用意する。二点間で直接跳ぶ場合も別に調べる。
    if internal:
        assert n == 15 and roles in ("OI", "IO")
        u, v = (9, 11) if roles == "OI" else (11, 9)
        moves = [(u, v, sites[v])]
    else:
        moves = []
        for i, (t, role) in enumerate(zip(sites, roles, strict=True)):
            outside = n + 2 * i
            if role != "R":
                state.add(outside)
                if role == "I":
                    moves.append((outside, t, sites[t]))
                else:
                    moves.append((t, outside, outside + 1))
    for move in moves:
        graph |= edges(move)
    for move in reversed(moves) if reverse else moves:
        state = jump(graph, state, *move)
    state = run(graph, state, after)
    local = state & set(range(n))
    remain = {v for v, r in zip(sites, roles, strict=True) if r == "R"}
    assert 0 in local and len(local) >= len(normal)
    assert local - set(range(0, n, 2)) <= remain
    assert independent(graph, state)


def cases(n):
    # 黒の番号は 0,...,k-1。各白に、黒の空でない部分集合を割り当てる。
    for k in range(1, (n - 2) // 2 + 1):
        black = list(bits((1 << k) - 1))
        white = [1 << i for i in range(k, n)]
        for rows in combinations_with_replacement(range(1, 1 << k), n - k):
            base = {b: 0 for b in black}
            for w, neighbors in zip(white, rows, strict=True):
                base[w] = neighbors
                for b in bits(neighbors):
                    base[b] |= w
            if not all(base.values()) or max(base[b].bit_count() for b in black) < 3:
                continue
            rest = sum(base)
            classes = {}
            while rest:
                part = component(base, rest & -rest)
                degrees = [base[b].bit_count() for b in bits(part & sum(black))]
                marked = sum(d != 2 for d in degrees)
                if sum(degrees) != part.bit_count() - 1 or marked > 1:
                    break
                for v in bits(part):
                    classes[v] = 2 if v in black else marked
                rest ^= part
            if rest:
                continue

            def rename(order):
                perm = dict(zip(black, order))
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
                if component(graph, 1).bit_count() == n:
                    yield graph, classes, k


def check():
    for n, sites in ((7, 1), (15, 2)):
        for status in product("OIR", repeat=sites):
            for reverse in (False, True):
                sample(n, "".join(status), reverse=reverse)
        print("roles", n, 3 ** sites)
    for status in ("OI", "IO"):
        sample(15, status, internal=True)
    print("inside", 2)
    tree = edges(range(11), [6, 11, 12, 13, 14])
    white = set(range(0, 15, 2))
    raw = max(30 + 10 * (len(p & white) - 8) + 5 * len(p - white)
              for p in ordinary(tree, set(range(1, 15))))
    assert raw == 0
    print("before switch", raw)
    least = [[100] * 3 for _ in range(3)]
    empty = 100
    for n in range(4, 10):
        boards = roots = 0
        for graph, classes, k in cases(n):
            boards += 1
            moves = operations(graph)
            for root, kind in classes.items():
                roots += 1
                if kind == 2:
                    empty = min(empty, n - 5 * (restricted(graph, root, moves) - k))
                    assert empty >= 2
                for i, s in enumerate((0, 1, -1)):
                    cost = exact(graph, root, moves, direction=s)
                    assert cost % 2 == 0
                    bound = n - 5 * (cost // 2 - k)
                    assert bound >= ((1, 3, 4), (0, 2, 2), (2, 4, 7))[kind][i]
                    least[kind][i] = min(least[kind][i], bound)
        print(n, boards, roots)
    print("min", *least, "black empty", empty)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    check()
