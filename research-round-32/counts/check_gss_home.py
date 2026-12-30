"""GssHome.md の局所変換を小さい状態で再生する。Python 3.12。"""

from collections import Counter
from itertools import product


def fire(x, u, a, v, b):
    """a u -> b v. x は Counter、v=None は出口。"""
    assert x[u] >= a
    x[u] -= a
    if v is not None:
        x[v] += b


def loss():
    """二点での減少閉路、または出口への道と単調な重み。"""
    types = [None, *product((1, 2), repeat=2)]
    kinds = Counter()
    reduced = 0
    for arc in product(types, repeat=4):
        for sinks in product(range(3), repeat=2):
            edges = {(u, v): t for (u, v), t in zip(
                product(range(2), repeat=2), arc, strict=True) if t}
            for v in range(2):
                w = 1 - v
                reachable = {v, w} if (v, w) in edges else {v}
                weights = []
                for c in product(range(1, 4), repeat=2):
                    if any(sinks[u] for u in reachable):
                        continue
                    if all(c[u]*a <= c[t]*b for (u, t), (a, b)
                           in edges.items() if u in reachable):
                        weights.append(c)
                # 終点に出口または長さ一の減少閉路があればよい。
                options = []
                for u in reachable:
                    path = [] if u == v else [(v, u)]
                    if sinks[u]:
                        options.append((path, [(u, None)]))
                    if edges.get((u, u)) == (2, 1):
                        options.append((path, [(u, u)]))
                if (v, w) in edges and (w, v) in edges:
                    a, b = edges[v, w]
                    c, d = edges[w, v]
                    if a*c > b*d:
                        options.append(([], [(v, w), (w, v)]))
                assert bool(weights) != bool(options)
                kinds[bool(options)] += 1
                for path, end in options:
                    for k in range(29, 33):
                        x = Counter({v: k})
                        u = v
                        if path:
                            a, b = edges[v, w]
                            for _ in range(k // a):
                                fire(x, v, a, w, b)
                            u = w
                        if len(end) == 1:
                            t = end[0][1]
                            a, b = edges[u, t] if t is not None else (sinks[u], 0)
                            while x[u] >= a:
                                fire(x, u, a, t, b)
                        else:
                            a, b = edges[v, w]
                            c, d = edges[w, v]
                            while x[v] >= a*c:
                                for _ in range(c):
                                    fire(x, v, a, w, b)
                                for _ in range(b):
                                    fire(x, w, c, v, d)
                        assert x.total() <= 8
                        reduced += 1
    print("loss", kinds[True], kinds[False], reduced)


def states(weight, low, high, even=()):
    """正の重みで low 以上 high 以下の全状態。"""
    names = sorted(weight, key=weight.get, reverse=True)
    x = Counter()

    def generate(i, rest):
        if i == len(names):
            if high - rest >= low:
                yield +x
            return
        v = names[i]
        for k in range(0, rest // weight[v] + 1, 2 if v in even else 1):
            x[v] = k
            yield from generate(i + 1, rest - k * weight[v])

    yield from generate(0, high)


def closure(weight, start, edges, upper):
    """指定の重みの上限を超えて移る辺はたどらない。"""
    names = tuple(weight)

    def key(x):
        return tuple(x[v] for v in names)

    reached, fired = {key(start)}, set()
    todo = [start]
    while todo:
        x = todo.pop()
        for e in edges:
            if x[e[0]] < e[1]:
                continue
            y = x.copy()
            fire(y, *e)
            if sum(weight[t]*k for t, k in y.items()) > upper:
                continue
            fired.add(e)
            if key(y) not in reached:
                reached.add(key(y))
                todo.append(y)
    return {k: Counter(dict(zip(names, k, strict=True))) for k in reached}, fired


def live():
    d = dict(p=2, q=2, r=1, w=4, H=8, J=8, K=4, A=4, B=2,
             P=4, Q=4, R=4, S=2)
    old = dict(p=2, q=2, r=1, w=4)
    paths = ["HPp", "HQq", "HRSr", "Hw"]
    original = [(v, 1, "r", 2) for v in "pq"]
    original += [("r", 2, v, 1) for v in "pq"]
    original += [(v, 2, "w", 1) for v in "pq"]
    extra = [(v, 1, "H", 2) for v in "pqr"]
    extra += [("w", 2, "H", 1), ("H", 2, "J", 1), ("J", 1, "K", 2),
              ("K", 2, "H", 1), ("H", 1, "A", 2), ("A", 1, "w", 2),
              ("A", 1, "B", 2), ("B", 2, "w", 1)]
    extra += [(u, 1, v, 2) for path in paths for u, v in zip(path, path[1:])]
    for u, a, v, b in original + extra:
        assert u != v and sorted([a, b]) == [1, 2]
        if u == "H" and v == "J":
            assert d[v]*b == 8
        elif (u in "pqr" and v == "H") or (u, v) == ("A", "w"):
            assert d[v]*b > d[u]*a
        else:
            assert d[u]*a == d[v]*b

    def restore(y):
        x = y.copy()

        def step(*e):
            assert e in extra
            fire(x, *e)

        for path in paths:
            for u, v in zip(path[1:], path[2:]):
                while x[u]:
                    step(u, 1, v, 2)
        for u, a, v, b in [("J", 1, "K", 2), ("K", 2, "H", 1),
                           ("A", 1, "w", 2), ("B", 2, "w", 1)]:
            while x[u]:
                step(u, a, v, b)
        for u in "pqr":
            while x[u]:
                step(u, 1, "H", 2)
        while x["w"] >= 2:
            step("w", 2, "H", 1)
        assert x["H"] >= 1
        if x["w"]:
            step("H", 1, "A", 2)
            step("A", 1, "w", 2)
            step("A", 1, "B", 2)
            step("B", 2, "w", 1)
            for _ in range(2):
                step("w", 2, "H", 1)
        while x["H"] >= 2:
            step("H", 2, "J", 1)
            step("J", 1, "K", 2)
            step("K", 2, "H", 1)
        assert +x == Counter(H=1)

    count = 0
    for x in states(d, 8, 16, even="KB"):
        restore(x)
        count += 1

    full, fired = closure(d, Counter(H=1), original + extra, 24)
    assert fired == set(original + extra)
    assert all(sum(x[v]*d[v] for v in x) >= 8 for x in full.values())

    dead, checked = 0, 0
    for mask in range(1 << len(original)):
        edges = [e for i, e in enumerate(original) if mask >> i & 1]
        reached, _ = closure(old, Counter(p=1, q=1), edges, 4)
        for x in reached.values():
            if x["w"]:
                assert +x == Counter(w=1)
                assert not any(x[u] >= a for u, a, _, _ in edges + extra)
                dead += 1
            else:
                v = next(u for u in "pqr" if x[u])
                fire(x, v, 1, "H", 2)
                restore(x)
                checked += 1
    print("live", dead, checked, count, len(full), len(fired))


def reversible():
    dead = total = checked = 0
    for b in range(2, 10):
        h = b+1
        extra = [(v, 1, "p", h) for v in "pq"]
        extra += [("t", h, "p", h), ("p", h, "t", h),
                  ("t", h+1, "p", h), ("p", h, "p", b)]

        def restore(y):
            x = y.copy()

            def step(*e):
                assert e in extra
                fire(x, *e)

            if x["p"] + x["q"] > 0:
                step("p" if x["p"] else "q", 1, "p", h)
            else:
                step("t", h, "p", h)
            while x["q"]:
                step("q", 1, "p", h)
            while x["t"]:
                step("p", h, "t", h)
                step("t", h+1, "p", h)
            while x["p"] >= h:
                step("p", h, "p", b)
            assert +x == Counter(p=b)

        weights = dict(p=1, q=1, t=1)
        for x in states(weights, b, 3*b):
            if x == Counter(t=b):
                assert not any(x[u] >= a for u, a, _, _ in extra)
            else:
                restore(x)
                checked += 1
        for r, s, t in product(range(1, b+2), repeat=3):
            original = [("p", r, "q", r), ("q", s, "p", s), ("q", t, "t", t)]
            reached, _ = closure(weights, Counter(p=b), original, b)
            dead += int((0, 0, b) in reached)
            total += 1
            for x in reached.values():
                if x["t"] != b:
                    restore(x)
    print("reversible", total, dead, checked)


if __name__ == "__main__":
    loss()
    live()
    reversible()
