"""一入力・有限容量で、固定された多重集合を実行する。Python 3.12、標準ライブラリ。

手 (p, out, r) は入力点 p から一個を取り、点ごとに out の個数を出す。
p=None は補給。重複数 r は判定時には展開しない。点の番号は 0 から。
capacities は正整数、初期・終了数・出力はその範囲、入力点での出力は零。
"""

from collections import Counter


def balanced(cap, x, t, actions):
    n = len(cap)
    assert len(x) == len(t) == n
    assert all(b > 0 and 0 <= a <= b and 0 <= z <= b for b, a, z in zip(cap, x, t))
    delta = list(x)
    for p, out, r in actions:
        assert len(out) == n and r >= 0 and all(0 <= u <= b for u, b in zip(out, cap))
        if p is not None:
            assert 0 <= p < n and out[p] == 0
            delta[p] -= r
        for v, count in enumerate(out):
            delta[v] += r * count
    return tuple(delta) == tuple(t)


def active_sites(actions):
    return {p for p, _, r in actions if r and p is not None}


def missed(x, actions, sites, slack):
    """σ と各手の一個ずつの除去。slack の各点は常に到達済み。"""
    edges = [(None, {i for i in sites if x[i]}, 1)]
    for p, out, r in actions:
        if r:
            edges.append((p, {i for i in sites if out[i]}, r))
    # 削除なしも調べる。個数が二以上なら一つ消しても到達性は同じ。
    for skip in [-1] + [j for j, (_, _, r) in enumerate(edges) if r == 1]:
        seen = set(slack)
        while True:
            count = len(seen)
            for j, (p, dest, _) in enumerate(edges):
                if j != skip and p not in sites - seen:
                    seen.update(dest)
            if len(seen) == count:
                break
        yield sites - seen


def unbounded(x, actions):
    sites = active_sites(actions)
    return not next(missed(x, actions, sites, set()))


def cuts(cap, x, t, actions, extra):
    """収支と各手の出力範囲は確認済み。ω の除去と、ω 以外の除去。"""
    sites = active_sites(actions)
    slack = {v for v in sites if t[v] < cap[v] or v in extra}
    return unbounded(x, actions) and not any(missed(x, actions, sites, slack))


def feasible(cap, x, t, actions, extra=()):
    """許可点 extra に全点で一つだけ共用の予備があるときの厳密判定。"""
    return balanced(cap, x, t, actions) and cuts(cap, x, t, actions, extra)


def blocks(cap, x, t, actions):
    """許可点を一つずつ必要とする互いに素な集合。無容量でも不能なら None。"""
    if not balanced(cap, x, t, actions) or not unbounded(x, actions):
        return None
    tight = {v for v in active_sites(actions) if t[v] == cap[v]}
    result = set()
    for v in sorted(tight):
        def contains_one(sites):
            return any(v in unseen for unseen in missed(x, actions, sites, ()))

        if not contains_one(tight):
            continue
        y = tight.copy()
        for j in sorted(tight - {v}):
            if contains_one(y - {j}):
                y.remove(j)
        result.add(frozenset(y))
    return {s for s in result if not any(r < s for r in result)}


def schedule(cap, x, t, actions, extra=(), order=None):
    """判定後、手の行番号の列を返す。order は補給だけの順の指定。"""
    if not feasible(cap, x, t, actions, extra):
        return None
    if order is not None:
        required = Counter({i: r for i, (p, _, r) in enumerate(actions) if p is None})
        assert Counter(order) == required
    steps = []
    todo = list(actions)
    x = tuple(x)
    supplies = 0
    while any(r for _, _, r in todo):
        for i, (p, out, r) in enumerate(todo):
            if r == 0 or (p is not None and not x[p]):
                continue
            if p is None and order is not None and i != order[supplies]:
                continue
            y = tuple(a + z - (v == p) for v, (a, z) in enumerate(zip(x, out)))
            over = [v for v, b in enumerate(cap) if y[v] > b]
            if over and (len(over) > 1 or over[0] not in extra or y[over[0]] > cap[over[0]]+1):
                continue
            todo[i] = p, out, r - 1
            if cuts(cap, y, t, todo, extra):
                steps.append(i)
                supplies += int(p is None)
                x = y
                break
            todo[i] = p, out, r
        else:
            raise AssertionError("no feasible first step")
    assert x == tuple(t)
    return steps


if __name__ == "__main__":
    # 印の総数と候補数が等しい場合にも、印のない手から始められる。
    ones = (1, 1, 1)
    triple = [(2, (0, 0, 0), 1), (1, (1, 0, 0), 1), (0, (0, 1, 1), 1)]
    assert schedule(ones, ones, ones, triple, {0, 1, 2}) == [0, 1, 2]
    # 347 が同時に 4,7 に作る穴と、その後の二手 745,478 を抜き出す。
    # 点順は 4,7,5,8。3 の消費を省略し 347 を唯一の補給にしている。
    b = (1, 1, 1, 1)
    start = (0, 0, 0, 0)
    actions = [(None, (1, 1, 0, 0), 1), (1, (1, 0, 1, 0), 1), (0, (0, 1, 0, 1), 1)]
    assert blocks(b, start, b, actions) == {frozenset((0, 1))}
    for j in ((), (0,), (1,)):
        print(j, schedule(b, start, b, actions, j))
    # 多重度を展開しない判定。
    for r in (1, 10**100):
        swap = [(0, (0, 1), r), (1, (1, 0), r)]
        assert not feasible((1, 1), (1, 1), (1, 1), swap)
        assert feasible((1, 1), (1, 1), (1, 1), swap, {0})
