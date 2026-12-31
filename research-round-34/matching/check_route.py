"""固定した九通りと長さ七・九の道の切替を局所検査し、別に全盤を調べる。"""

from itertools import combinations, combinations_with_replacement, permutations, product

from check_leaf_small import bits, component, exact, operations, restricted


# 幹、第一の枝、第二の枝、語、Q、切替対象の番号。
FORKS = (
    (2, 2, 2, "D", 4, (3,)),
    (2, 4, 4, "U", 2, (3,)),
    (2, 6, 6, "D", 0, (1, 11)),
    (3, 5, 5, "U", -2, (5,)),
    (3, 5, 5, "DC", 8, (10,)),
    (4, 4, 4, "D", 6, (7, 9)),
    (4, 4, 4, "DC", 6, (9,)),
    (6, 4, 4, "D", 10, (9, 11)),
    (6, 2, 4, "UC*", -4, (5,)),
)


def fork(a, b, c):
    # 幹から第一の枝に沿って 0,...,a+b、次に第二の枝を番号順に。
    n = a + b + c + 1
    black = 0
    graph = {1 << i: 0 for i in range(n)}
    for i in range(1, n):
        u = 1 << (a if i == a + b + 1 else i - 1)
        v = 1 << i
        graph[u] |= v
        graph[v] |= u
        if not black & u:
            black |= v
    return graph, black


def closure(states, jumps, at_least=0):
    seen = set(states)
    todo = list(seen)
    for p in todo:
        if p.bit_count() <= at_least:
            continue
        for xy, z in jumps:
            if p & xy == xy and not p & z:
                q = p ^ xy ^ z
                if q not in seen:
                    seen.add(q)
                    todo.append(q)
    return seen


def prepare(graph, op, jumps):
    states = {sum(graph)}
    for k in op:
        if k == "D":
            nxt = {p ^ 1 for p in states if p & 1}
        elif k == "U":
            nxt = {p ^ 1 ^ v for p in states if p & 1 for v in bits(p & graph[1])}
        else:
            assert k == "C"
            nxt = {p | 1 for p in states if not p & 1}
        states = closure(nxt, jumps)
    return states


def switches(a, b, c, word, score, sites):
    graph, black = fork(a, b, c)
    jumps = [(x | y, z) for y, row in graph.items()
             for x in bits(row) for z in bits(row) if x != z]
    n = len(graph)
    sites = [1 << v for v in sites]
    assert sum(sites) & black == sum(sites) and all(t in graph for t in sites)
    vacant = 0
    if c == 0:
        # 旧根 3 の U を代行した直後。旧部分の手を終え、3 は空。
        assert a == 3 and b in (7, 9) and word == "D"
        states = closure({sum(graph) ^ (1 << 1) ^ (1 << 3)}, jumps)
        vacant = 1 << 3
    else:
        states = prepare(graph, word.rstrip("*"), jumps)
        if word.endswith("*"):
            vacant = 1
            assert not sum(sites) & graph[1]
            states = {p for p in states if not p & 1}
            # 仕上げの間に 0 が外部から埋まっても影響させない。
            jumps = [(xy, z) for xy, z in jumps if not (xy | z) & 1]

    def independent(p):
        return not any(p & graph[v] for v in bits(p))

    target, residue = divmod(score - 2 * n, 10)
    target += n - black.bit_count()
    assert residue == 0 and target > 0
    assert any(p.bit_count() == target and p & black == sum(sites)
               and not p & vacant and independent(p) for p in states)
    for roles in product("OIR", repeat=len(sites)):
        starts, middles, free = (sum(t for t, r in zip(sites, roles, strict=True) if r == k)
                                 for k in "OIR")
        # 中点が受け取る穴は、その組合せごとに異なってよい。
        ready = set()
        for dest in product(*(bits(graph[t]) for t in bits(middles))):
            if len(set(dest)) != len(dest):
                continue
            holes = sum(dest)
            assert not holes & black
            for p in states:
                if p & holes or p & (starts | middles) != (starts | middles):
                    continue
                q = p ^ starts ^ middles ^ holes
                assert q.bit_count() == p.bit_count() - starts.bit_count()
                if q.bit_count() >= target:
                    ready.add(q)
        # 一手で一駒減る。目標個数に達すれば、始点の負担込みで通常列以下。
        assert any(p.bit_count() >= target and not p & ((black & ~free) | vacant)
                   and independent(p) for p in closure(ready, jumps, target)), (word, roles)
    print(a, b, c, word, score, 3 ** len(sites))


def cases(n):
    for k in range(2, (n - 3) // 2 + 1):
        black = list(bits((1 << k) - 1))
        white = [1 << i for i in range(k, n)]
        for rows in combinations_with_replacement(range(1, 1 << k), n - k):
            if sum(row.bit_count() for row in rows) != n - 1:
                continue
            base = {b: 0 for b in black}
            for w, row in zip(white, rows, strict=True):
                base[w] = row
                for b in bits(row):
                    base[b] |= w
            if min(base[b].bit_count() for b in black) < 2 or component(base, 1) != sum(base):
                continue
            high = sum(b for b in black if base[b].bit_count() >= 3)
            if high.bit_count() < 2:
                continue

            def along(v, passed):
                passed |= v
                if high & passed == high:
                    return True
                return any(along(u, passed) for u in bits(base[v] & ~passed))

            if not any(along(b, 0) for b in bits(high)):
                continue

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
                yield graph, black


def check():
    for case in FORKS:
        switches(*case)
    switches(3, 7, 0, "D", 2, (5, 7))
    switches(3, 9, 0, "D", -4, (5, 9))
    observed = [[100] * 3 for _ in range(2)]
    empty = 100
    for n in range(7, 11):
        boards = roots = 0
        for graph, black in cases(n):
            boards += 1
            moves = operations(graph)
            for root in graph:
                roots += 1
                kind = int(root in black)
                if kind:
                    empty = min(empty, n - 5 * (restricted(graph, root, moves) - len(black)))
                    assert empty >= 1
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
