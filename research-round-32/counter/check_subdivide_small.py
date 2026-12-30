"""内点を入れた小さい盤と、補修で使う局面を原規則から調べる。"""
from collections import Counter, deque
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product


def boards():
    yield 1, ()
    for k in range(2, 5):
        options = [(i, j, d) for i, j in combinations(range(k), 2) for d in (3, 4, 5, 6)]
        for m in range(k - 1, 5):
            for edges in combinations_with_replacement(options, m):
                if any(d == 3 for _, _, d in edges) and any(d % 3 for _, _, d in edges):
                    continue
                if k + sum(d - 1 for _, _, d in edges) > 16:
                    continue
                seen = {0}
                for _ in range(k - 1):
                    for i, j, _ in edges:
                        if seen.intersection((i, j)):
                            seen.update((i, j))
                if len(seen) < k:
                    continue

                def rename(p):
                    return tuple(sorted((*sorted((p[i], p[j])), d) for i, j, d in edges))

                if edges == min(map(rename, permutations(range(k)))):
                    yield k, edges


def make_graph(k, edges):
    adj = [0] * (k + sum(d - 1 for _, _, d in edges))
    p = k
    for i, j, d in edges:
        path = [i, *range(p, p + d - 1), j]
        p += d - 1
        for a, b in zip(path, path[1:]):
            adj[a] |= 1 << b
            adj[b] |= 1 << a
    assert p == len(adj)
    return adj


def independence(adj):
    @cache
    def alpha(s):
        if not s:
            return 0
        i = s.bit_length() - 1
        t = s ^ (1 << i)
        return max(alpha(t), 1 + alpha(t & ~adj[i]))
    return alpha((1 << len(adj)) - 1)


def by_components(k, edges):
    """偶数長の道でつながる成分のうち木だけを選ぶ。"""
    components = [{i} for i in range(k)]
    for i, j, d in edges:
        if d % 2 == 0:
            a = next(s for s in components if i in s)
            b = next(s for s in components if j in s)
            if a != b:
                components.remove(b)
                a.update(b)
    trees = [s for s in components
             if sum(i in s and d % 2 == 0 for i, _, d in edges) == len(s) - 1]
    bonus = 0
    for r in range(1, len(trees) + 1):
        for choice in combinations(trees, r):
            used = set().union(*choice)
            if all(i not in used or j not in used for i, j, d in edges if d % 2):
                bonus = r
    return sum(d // 2 for _, _, d in edges) + bonus


def minimum(adj, x):
    n = len(adj)
    full = (1 << n) - 1
    bit = 1 << x
    jumps = []
    for i, nb in enumerate(adj):
        neighbors = [1 << j for j in range(n) if nb >> j & 1]
        for v, w in permutations(neighbors, 2):
            jumps.append(((1 << i) | v, w))

    def moves(s):
        for take, put in jumps:
            if s & take == take and not s & put:
                yield 1, s ^ take ^ put
        if s & bit:
            yield 1, s ^ bit
            for j in range(n):
                if adj[x] >> j & 1:
                    # 隣点が占有なら U、空なら L。
                    yield 1, s ^ bit ^ (1 << j)
        else:
            yield 0, s | bit

    distance = {full: 0}
    queue = deque([(full, 0)])
    while queue:
        s, h = queue.popleft()
        if distance[s] != h:
            continue
        if not any(s & nb for i, nb in enumerate(adj) if s >> i & 1):
            return h
        for cost, t in moves(s):
            if t in distance and distance[t] <= h + cost:
                continue
            distance[t] = h + cost
            if cost:
                queue.append((t, h + cost))
            else:
                queue.appendleft((t, h + cost))
    raise AssertionError("終点なし")


def repairs(r):
    # 各組は (a,b,z)。共通の y と合わせて y-a-b と切断辺 bz を表す。
    options = [(a, b, z) for a, b, z in product((0, 1), repeat=3) if not (a and b)]
    total = 0
    for y0 in (0, 1):
        for state in product(options, repeat=r):
            if y0 and any(a for a, _, _ in state):
                continue
            total += 1
            y = y0
            used = 0
            results = []
            for a, b, z in state:
                if z and b:
                    assert not a
                    z, b, a = 0, 0, 1
                    used += 1
                    if y:
                        assert a and not b
                        y, a, b = 0, 0, 1
                        used += 1
                results.append((a, b, z))
            assert y <= y0 and used <= y0 + sum(b for _, b, _ in state)
            assert all(not (y * a or a * b or b * z) for a, b, z in results)
    return total


def three_repairs(r):
    # 元点三つ。各道を (u,p,q,v) とし、切った辺は up。v は色 c。
    total = 0
    for marks in product((0, 1), repeat=3):
        choices = [(i, j) for i in range(3) for j in range(3) if i != j and not marks[j]]
        for ends in product(choices, repeat=r):
            for core in product((0, 1), repeat=3):
                for arms in product(((0, 0), (1, 0), (0, 1)), repeat=r):
                    if any(q and core[v] for (_, v), (_, q) in zip(ends, arms)):
                        continue
                    total += 1
                    budget = sum((1 if marks[i] else 5) * s for i, s in enumerate(core))
                    budget += 4 * sum(p for p, _ in arms)
                    state = list(core)
                    used = 0
                    after = []
                    for (u, v), (p, q) in zip(ends, arms):
                        if state[u] and p:
                            assert not q
                            state[u], p, q = 0, 0, 1
                            used += 1
                            if state[v]:
                                assert q and not p
                                state[v], q, p = 0, 0, 1
                                used += 1
                        after.append((p, q))
                    saved = sum(s for mark, s in zip(marks, state) if not mark)
                    assert 5 * (used + saved) <= budget
                    for (u, v), (p, q) in zip(ends, after):
                        assert not (state[u] * p or p * q or q * state[v])
    return total


def extra_repairs(k):
    # W の占有点 k 点での追加辺。各手順で見る内点 p はその場で両状態を検査する。
    def proof(edges, available):
        if not edges:
            return 1
        degree = Counter(v for e in edges for v in e)
        v, d = degree.most_common(1)[0]
        neighbors = sorted(i for e in edges if v in e for i in e if i != v)
        assert len(neighbors) == d and set(degree) <= available
        count = 0
        for occupied in (False, True):
            w, p = k, k + 1
            state = set(available)
            if occupied:
                state.add(p)
            used = 0

            def jump(x, y, z):
                nonlocal used
                assert x != y and x in state and y in state and z not in state
                state.difference_update((x, y))
                state.add(z)
                used += 1

            jump(neighbors[0], v, w)
            if p in state:
                jump(p, w, v)
                if d > 1:
                    jump(neighbors[1], v, w)
            assert w not in state or (v not in state and p not in state)
            remaining = [e for e in edges if set(e) <= state]
            unspent = available & state
            if d == 1:
                assert all(v not in e for e in remaining)
                unspent.discard(v)
            assert len(unspent) + used <= len(available)
            count += proof(remaining, unspent)
        return count

    options = list(combinations(range(k), 2))
    return sum(proof(edges, set(range(k)))
               for r in range(len(options) + 1) for edges in combinations(options, r))


if __name__ == '__main__':
    count = Counter()
    rooted = Counter()
    slack = []
    for order, links in boards():
        graph = make_graph(order, links)
        alpha = independence(graph)
        assert alpha == by_components(order, links)
        count[order] += 1
        for root in range(len(graph)):
            h = minimum(graph, root)
            value = len(graph) - 5 * (h + alpha - len(graph))
            assert value >= 1, (order, links, root, h)
            rooted[order] += 1
            slack.append(value)
    for order in sorted(count):
        print('core', order, count[order], rooted[order])
    print('direct', sum(count.values()), len(slack), min(slack))
    print('repair', *(repairs(r) for r in range(1, 5)))
    print('three-repair', *(three_repairs(r) for r in range(1, 4)))
    print('extra-repair', *(extra_repairs(k) for k in range(2, 7)))
