"""Dyadic.md の有限検査。Python 3.12、標準ライブラリのみ。"""

from collections import Counter
from itertools import product

from dyadic import Layer, Doubles, bits, launch, truth


def oriented(t, s):
    for u, v, d in t.edges:
        if d < t.M:
            yield (v, u, d) if s else (u, v, d)


def exposure(t, s, alpha):
    """一度でも受け取れる点を過大評価。選択側はどの点でも無制限に出せる。"""
    chosen = set(enumerate(alpha, 1))
    reachable = {v for v, c in enumerate(t.owner) if c in chosen}
    adjacency = [[] for _ in t.owner]
    for u, v, d in oriented(t, s):
        adjacency[u].append(v)
        if t.p[s][u] >= d:
            reachable.add(v)
    todo = list(reachable)
    while todo:
        for v in adjacency[todo.pop()]:
            if v not in reachable:
                reachable.add(v)
                todo.append(v)
    return reachable


def check_structure(t):
    edges = set(t.edges)
    assert len(edges) == len(t.edges)
    assert 4*t.n*t.E < t.Q and 2*t.F < t.M
    assert t.J is None or t.owner[t.J] == "J"
    for v in range(len(t.owner)):
        if v != t.hub:
            assert (t.hub, v, t.M) in edges and (v, t.hub, t.M) in edges
    for u, v, d in edges:
        assert u != v and 0 < d <= t.M and not d & (d-1)
        if d == t.M:
            assert t.hub in (u, v)
        if t.owner[u] != t.owner[v] and d % t.Q:
            assert u == t.J and d == 1
            assert v in (t.D[t.i-1, 0], t.D[t.i-1, 1])
    for s, p in enumerate(t.p):
        assert p.total() == t.M and all(x > 0 and x % t.u == 0 for x in p.values())
        assert p[t.C[s]] > t.M//2 and p[t.C[1-s]] == 0
        assert not any(u == t.C[s] for u, _, _ in oriented(t, s))
        sums = Counter()
        for v, x in p.items():
            sums[t.owner[v]] += x
        assert all(sums[c] == t.A for c in t.groups)
        for alpha in product((0, 1), repeat=t.i-1):
            possible = exposure(t, s, alpha)
            assert t.C[1-s] not in possible
            if t.child is None:
                for (sign, (ell, b)), v in t.S.items():
                    if sign == s and b != alpha[ell-1]:
                        assert v not in possible
                blocked = [j for j in range(len(t.clauses))
                           if t.B[s, j] not in possible]
                assert bool(blocked) == (not truth(t.quantifiers, t.clauses, alpha))
                for j in blocked:
                    assert p[t.B[s, j]] > t.n*t.E
            else:
                assert t.select[s] not in possible
        if t.child is None:
            continue
        assert t.H > t.T + t.eta + t.E
        assert t.E < t.child.Q and t.E + t.Q == t.child.E
        for c in [None, *t.groups]:
            items, h, g, out = t.chains[s, c]
            assert items and len(items) == len(h) == len(g)-1
            assert p[g[0]] == p[g[-1]] == t.u
            assert all(d % (2*t.u) == 0 for _, d in items)
            wanted = Counter()
            for vs, d in (items if c is not None else items[:-1]):
                v, = vs
                wanted[v] += d
            assert wanted == Counter({v: x for v, x in t.child.p[1-s].items()
                                       if t.owner[v] == c})
            if c is not None:
                assert p[out] == t.Q - 2*t.u
                for q in bits(t.A):
                    b = t.pay[s, c, q]
                    assert p[b] == t.H-q > t.n*t.E
    if t.child is not None:
        check_structure(t.child)


def check_selectors(t, alpha=()):
    """子の二つの入口の選択肢と重み一の無向連結性を弧から読む。"""
    if t.child is None:
        return all(any(t.B[0, j] == v for v in exposure(t, 0, alpha))
                   for j in range(len(t.clauses)))
    sides = []
    for s in (0, 1):
        choices = {v for u, v, d in oriented(t, s) if u == t.select[s] and d == t.eta}
        sides.append([b for b in (0, 1) if t.X[s, (t.i, b)] in choices])
    adj = [[] for _ in t.child.owner]
    for u, v, d in t.child.edges:
        if d == 1:
            adj[u].append(v)
            adj[v].append(u)
    source = t.X[0, (t.i, 0)]
    seen, todo = {source}, [source]
    while todo:
        for v in adj[todo.pop()]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    assert t.X[1, (t.i, 0)] in seen
    crossed = t.X[1, (t.i, 1)] in seen
    answer = [check_selectors(t.child, alpha+(b,)) for b in (0, 1)]
    return any((a == b or crossed) and answer[a] and answer[b]
               for a, b in product(*sides))


def replay(t, runs, s=0):
    edges = set(oriented(t, s))
    state = t.p[s].copy()
    for u, v, d, total in runs:
        assert (u, v, d) in edges
        assert total > 0 and total % d == 0 and state[u] >= total
        state[u] -= total
        state[v] += total
    assert state == Counter({t.C[s]: t.M})


def check_weighted(t, runs):
    net = Doubles(t)
    w = net.weights
    assert sum(w[v] for v in net.start) == w[net.goal]
    assert all(0 < x <= 2*t.M and not x & (x-1) for x in w)
    for u, v in net.links():
        assert w[u] == 2*w[v] or w[v] == 2*w[u]
    # 出発点と最終点を含め、両向きに全ての点へ達するか。
    for s in (0, 1):
        adj = [None]*len(w)
        for a, b in net.links():
            u, v = (b, a) if s else (a, b)
            if adj[u] is None:
                adj[u] = []
            adj[u].append(v)
        stack, visited = [net.goal], bytearray(len(w))
        visited[net.goal] = 1
        while stack:
            for v in adj[stack.pop()]:
                if not visited[v]:
                    visited[v] = 1
                    stack.append(v)
        assert all(visited)
    length = net.execute(runs) if runs else 0
    return len(w), length


def check_chain():
    cases = possible = 0
    # u=1。各 h の受取量は d の非負整数倍で合計を固定。
    for size in range(1, 5):
        for ds in product((2, 4, 8), repeat=size):
            budget = sum(ds)
            for paid in product(*(range(0, budget+1, d) for d in ds)):
                if sum(paid) != budget:
                    continue
                cases += 1
                # g の左から順に、h の今回の量の全ての分け方を試す。
                carry = {1}
                for x in paid:
                    carry = {x-y for y in range(x+1) for c in carry
                             if (c+y) % 2 == 0}
                ok = any((c+1) % 2 == 0 for c in carry)
                assert ok == (paid == ds)
                possible += ok
    print("chain", cases, possible)


def clauses_for_table(n, mask):
    rows = []
    for j, alpha in enumerate(product((0, 1), repeat=n)):
        if not mask >> j & 1:
            rows.append(tuple(-ell if b else ell for ell, b in enumerate(alpha, 1)))
    return rows or [(1, -1)]


def check_tables(n):
    yes = no = roots = max_vertices = max_steps = 0
    for mask in range(1 << (1 << n)):
        clauses = clauses_for_table(n, mask)
        for prefix in product("AE", repeat=n):
            t = Layer("".join(prefix), clauses)
            check_structure(t)
            expected = [bool(mask >> j & 1) for j in range(1 << n)]
            for q in reversed(prefix):
                combine = all if q == "A" else any
                expected = [combine(expected[j:j+2]) for j in range(0, len(expected), 2)]
            assert expected[0] == truth(prefix, clauses) == check_selectors(t)
            if expected[0]:
                yes += 1
                for s in (1, 0):
                    runs, rest = launch(t, s)
                    assert not rest
                    replay(t, runs, s)
                    roots += 1
            else:
                no += 1
                runs = []
            if n == 1:
                size, length = check_weighted(t, runs)
                max_vertices = max(max_vertices, size)
                max_steps = max(max_steps, length)
    print("tables", n, yes, no, roots)
    if n == 1:
        print("weighted", n, max_vertices, max_steps)


def check_all(n):
    t = Layer("A"*n, [(j, -j) for j in range(1, n+1)])
    check_structure(t)
    runs, rest = launch(t, 0)
    assert not rest
    replay(t, runs)
    if n == 2:
        print("weighted", n, *check_weighted(t, runs))
    leaf = t
    while leaf.child is not None:
        leaf = leaf.child
    labels = {}
    for key, v in leaf.S.items():
        sign, c = key
        x = leaf.X[key]
        labels[(v, x) if sign else (x, v)] = c
    signals = []
    for u, v, d, count in runs:
        if (u, v) in labels:
            assert count == d == leaf.Q
            signals.append(labels[u, v])
    patterns = set()
    for j in range(len(signals)-n+1):
        row = dict(signals[j:j+n])
        if len(row) == n:
            patterns.add(tuple(row[i] for i in range(1, n+1)))
    assert len(patterns) == 1 << n
    print("all", n, len(t.owner), len(t.edges), len(runs), len(patterns))


if __name__ == "__main__":
    check_chain()
    check_tables(1)
    check_tables(2)
    check_all(2)
    check_all(3)
