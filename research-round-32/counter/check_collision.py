"""三、四点の一流入集合での置換と、補修に使う辺の選び方を検査する。"""
from collections import Counter, defaultdict, deque
from itertools import combinations, combinations_with_replacement, permutations, product


SEED = 8  # 外へ出す手の印 1, 2, 4 と区別する。


def bit(i):
    return 1 << i


def edge(i, j):
    assert i != j
    a, b = sorted((i, j))
    return bit(b * (b - 1) // 2 + a)


def returns(i, k):
    """局所出力ごとに（必要な辺、必要な根の隣点、外部出力の形）を記す。"""
    result = defaultdict(list)
    for j in range(k):
        if i == j:
            continue
        for h in range(k):
            if h != i and h != j:
                result[bit(j) | bit(h)].append((edge(i, j) | edge(j, h), 0, 0))
        result[bit(j)].extend([
            (edge(i, j), bit(j), 0),
            (0, bit(i) | bit(j), 0),
            (edge(i, j), 0, 1),  # i-j-外
            (0, 0, 2),  # i-外-j
        ])
    return result


def emissions(k, width, b):
    """入力と出力の収支、各真部分集合への流入下界を課す。"""
    points = range(k)
    for start in combinations(points, width):
        seed = sum(bit(i) for i in start)
        base = list(points) + (list(start) if width == 1 else [])
        for tail in combinations_with_replacement(points, b - len(base)):
            inputs = base + list(tail)
            choices = [returns(i, k) for i in inputs]
            for outputs in product(*choices):
                y = [int(i in start) - inputs.count(i)
                     + sum(bool(bit(i) & w) for w in outputs) for i in points]
                if min(y) <= 0:
                    continue
                if any(bool(seed & x) + sum(bool(w & x) and not bit(i) & x
                           for i, w in zip(inputs, outputs)) < 2
                       for x in range(1, bit(k) - 1)):
                    continue
                first_edge = edge(*start) if width == 2 else 0
                kinds = [c[w] for c, w in zip(choices, outputs)]
                yield seed, inputs, outputs, y, first_edge, kinds


def cases(k, width, b):
    points = range(k)
    for seed, inputs, outputs, y, first_edge, kinds in emissions(k, width, b):
        for steps in product(*kinds):
            graph = first_edge
            ports = 1
            labels = 0
            for i, out, (pairs, required, kind) in zip(inputs, outputs, steps):
                graph |= pairs
                ports |= required
                if kind:
                    j = out.bit_length() - 1
                    graph |= edge(j, k + labels)
                    if kind == 2:
                        graph |= edge(i, k + labels)
                    labels += 1
            for count in range(sum(y) - k + 1):
                for exits in combinations_with_replacement(points, count):
                    local = [y[i] - exits.count(i) for i in points]
                    if min(local) <= 0:
                        continue
                    assert labels + count <= 3
                    extra = sum(bit(i) for i in points if local[i] > 1)
                    yield seed, graph, ports | extra, labels, exits


def actions(k, seed, graph, ports, labels, exits):
    """組は（消費点マスク、局所出力マスク、印、隣の代表へも出せるか）。"""
    yield 0, seed, SEED, False
    for d, i in enumerate(exits, labels):
        yield bit(i), 0, bit(d), False
    for j in range(k):
        v = bit(j)
        for d in range(labels):
            a = k + d
            if not graph & edge(j, a):
                continue
            if v & ports:
                yield 0, v, bit(d), False
            for i in range(k):
                if i != j and graph & (edge(i, j) | edge(i, a)):
                    yield bit(i), v, bit(d), False
        for h in range(k):
            if h == j:
                continue
            near = bool(graph & edge(j, h))
            if v & ports and (near or bit(h) & ports):
                yield bit(h), v, 0, near and j == 0
            if near:
                pair = v | bit(h)
                if v & ports:
                    yield 0, pair, 0, False
                for i in range(k):
                    if i != j and i != h and graph & edge(i, j):
                        yield bit(i), pair, 0, False
    # 外の隣接代表 r と組にした生成を局所的には一点だけ書く。
    yield 0, 1, 0, True


def exception(k, b, case):
    """補題の第三の場合であることを、点名と印の付け替えを許して確認。"""
    if (k, b) != (4, 4):
        return False
    for u, v, h in permutations((1, 2, 3)):
        for z, w in ((4, 5), (5, 4)):
            graph = (edge(0, u) | edge(u, v) | edge(v, h)
                     | edge(h, z) | edge(h, w) | edge(w, 0))
            if case == (1 | bit(u), graph, 1, 2, ()):
                return True
    return False


def replace(k, b, case):
    _, _, ports, labels, exits = case
    full = bit(k) - 1
    limit = 1 + b + len(exits)
    pending = SEED | (bit(labels + len(exits)) - 1)
    start = (0, pending, False)
    queue = deque([start])
    seen = {start: ()}
    moves = tuple(actions(k, *case))
    offer = None
    while queue:
        state = queue.popleft()
        holes, left, bonus = state
        path = seen[state]
        if left == 0:
            if holes == full:
                return 1, path
            if holes == full - 1 and bonus:
                offer = path
        if len(path) == limit:
            continue
        for move in moves:
            u, w, mark, give = move
            if u & holes != u or w & holes & ~ports or mark & left != mark:
                continue
            goal = ((holes ^ u) | w, left ^ mark, bonus or give)
            if goal not in seen:
                seen[goal] = path + (move,)
                queue.append(goal)
    if offer is not None:
        return 2, offer
    assert exception(k, b, case), case
    return 3, None


def check_counts(k, b, case, donor, path):
    """順序を使わず、置換後の局所切断、収支、印を再計算する。"""
    _, _, ports, labels, exits = case
    assert len(path) <= 1 + b + len(exits)
    assert not donor or any(give for _, _, _, give in path)
    marks = sorted(mark for _, _, mark, _ in path if mark)
    assert marks == [bit(i) for i in range(labels + len(exits))] + [SEED]
    active = 0
    for i in range(k):
        out = sum(bool(w & bit(i)) for _, w, _, _ in path)
        used = sum(u == bit(i) for u, _, _, _ in path)
        if used:
            active |= bit(i)
        assert out - used >= 1 - (donor and i == 0)
        assert bit(i) & ports or out - used == 1
    x = active
    while x:
        e = sum(bool(w & x) and not u & x for u, w, _, _ in path)
        assert e + (donor and bool(x & 1)) >= 2
        x = (x - 1) & active


def pair_edges(edges):
    hit = 0
    result = []
    for e in edges:
        if not e & hit:
            hit |= e
            result.append(e)
    return hit, result


def check_graph(n):
    """独立な渡し手の集合を指定した全ラベル付き衝突グラフ。"""
    count = 0
    pairs = [bit(i) | bit(j) for i, j in combinations(range(n), 2)]
    for mask in range(bit(len(pairs))):
        edges = [e for t, e in enumerate(pairs) if bit(t) & mask]
        for light in range(bit(n)):
            if any(not e & ~light for e in edges):
                continue
            count += 1
            cleared, pay = pair_edges(e for e in edges if not e & light)
            residual = [e for e in edges if not e & cleared]
            heavy = 0
            for e in residual:
                heavy |= e & ~light
            hit, selected = pair_edges(residual)
            send = []
            if len(selected) * 2 <= heavy.bit_count():
                pay.extend(selected)
            else:
                send = selected
                for i in range(n):
                    if bit(i) & heavy & ~hit:
                        pay.append(next(e for e in residual if e & bit(i)))
            assert 2 * len(pay) <= n - light.bit_count()
            removed = 0
            for e in pay:
                removed |= e
            for e in send:
                removed |= e & ~light
            assert all(e & removed for e in edges)
    return count


if __name__ == '__main__':
    for size in (3, 4):
        for width in (2, 1):
            for b in range(size + (width == 1), 7 - width):
                table = Counter(cases(size, width, b))
                counts = Counter()
                for data in table:
                    mode, word = replace(size, b, data)
                    if word is not None:
                        check_counts(size, b, data, mode == 2, word)
                    counts[mode] += 1
                print('local', size, width, b, table.total(), len(table),
                      counts[1], counts[2], counts[3])
    for order in range(1, 7):
        print('conflicts', order, check_graph(order))
