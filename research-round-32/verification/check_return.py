"""Return.md の元の向き、逆向き、追加後の三系と復元列を照合。"""


def net(mask):
    # w=4、二つの受け皿 r,s は重み 2。v は重み 1。
    d = dict(w=4, a=2, b=2, v=1, r=2, s=2)
    edges = [("w", 1, "a", 2), ("w", 1, "b", 2), ("a", 1, "v", 2),
             ("v", 2, "a", 1), ("b", 1, "v", 2), ("v", 2, "b", 1),
             ("v", 2, "r", 1), ("v", 2, "s", 1)]
    # 両端への専用の中継点を使う道は固定する。
    d.update(o=1, p=1)
    edges += [("a", 1, "o", 2), ("b", 1, "p", 2),
              ("o", 2, "r", 1), ("p", 2, "s", 1)]
    old = edges[:2] + edges[8:]
    for i in range(6):
        if mask >> i & 1:
            old.append(edges[2+i])
    assert edges[2] in old
    for a, i, b, j in old:
        assert i * d[a] == j * d[b]
    extra = [(x, 1, "w", 2) for x in d if x not in "wrs"]
    extra += [(x, 2, "w", 1) for x in "rs"]
    d.update(J=4, K=2)
    extra += [("w", 2, "J", 1), ("J", 1, "K", 2), ("K", 2, "w", 1)]
    for a, i, b, j in extra:
        assert a != b and {i, j} == {1, 2}
        if a == "w" and b == "J":
            assert d[b] == 4
        else:
            assert i * d[a] <= j * d[b]
    return d, old, extra


def move(x, edge):
    a, i, b, j = edge
    assert x[a] >= i
    x[a] -= i
    x[b] += j


def explore(d, edges, start, bound):
    def key(x):
        return tuple(x[a] for a in d)
    pending = [start]
    seen = {key(start)}
    while pending:
        x = pending.pop()
        for e in edges:
            if x[e[0]] < e[1]:
                continue
            y = x.copy()
            move(y, e)
            w = sum(y[a]*d[a] for a in d)
            assert w >= 4
            if w <= bound and key(y) not in seen:
                seen.add(key(y))
                pending.append(y)
    return seen


def state(d, **kw):
    return {v: kw.get(v, 0) for v in d}


def restore(d, edges, x):
    def go(*e):
        assert e in edges
        move(x, e)
    while x["J"]:
        go("J", 1, "K", 2)
    while x["K"]:
        go("K", 2, "w", 1)
    for a in d:
        if a not in "wrsJK":
            while x[a]:
                go(a, 1, "w", 2)
    for r in "rs":
        while x[r] >= 2:
            go(r, 2, "w", 1)
    assert x["w"] > 0
    for r, b, c in [("r", "a", "o"), ("s", "b", "p")]:
        if x[r]:
            go("w", 1, b, 2)
            for _ in range(2):
                go(b, 1, c, 2)
            go(c, 2, r, 1)
            go(r, 2, "w", 1)
            while x[c]:
                go(c, 1, "w", 2)
    while x["w"] >= 2:
        go("w", 2, "J", 1)
        go("J", 1, "K", 2)
        go("K", 2, "w", 1)
    assert x == state(d, w=1)


def main():
    success = total = 0
    combined = set()
    for mask in range(1, 64, 2):
        d, old, extra = net(mask)
        start, target = state(d, w=1), state(d, r=1, s=1)
        src, dst = tuple(start.values()), tuple(target.values())
        rev = [(b, j, a, i) for a, i, b, j in old]
        good = src in explore(d, rev, target, 4)
        assert good == (dst in explore(d, old, start, 4))
        both = explore(d, old+extra, start, 10)
        assert good == (dst in both)
        assert not any(target[a] >= i for a, i, _, _ in old+extra)
        success += good
        total += len(both)
        combined.update(both)
    combined.remove(dst)
    d, old, extra = net(1)  # 全ての例に共通する手だけで戻す。
    for key in combined:
        restore(d, old+extra, dict(zip(d, key, strict=True)))
    print("return", 32, success, total, len(combined))


if __name__ == "__main__":
    main()
