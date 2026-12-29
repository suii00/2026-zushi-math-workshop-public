"""容量二の一か所入力で、3SAT からの変換を直接再生し、別に全探索する。"""
from functools import cache
from itertools import combinations_with_replacement, product


def build(n, clauses):
    m = len(clauses)
    assert m and all(len(row) == 3 and all(1 <= abs(i) <= n for i in row)
                     for row in clauses)
    actions = {}
    source, target = set(), {}

    def step(tag, x, y, z=None):
        assert tag not in actions
        heads = (y,) if z is None else (y, z)
        assert x not in heads and len(set(heads)) == len(heads)
        actions[tag] = x, 3-len(heads), heads

    source.add(("first", 0))
    for phase in ("first", "second"):
        for i in range(n):
            j = (phase, i+1)
            if i+1 == n and phase == "first":
                j = ("gate", 0)
            step((phase, i), (phase, i), ("key", i+1), j)
    target["second", n] = 1

    for a in range(1, n+1):
        for v in (a, -a):
            use = [j for j, row in enumerate(clauses) for lit in row if lit == v]
            x = ("key", a)
            for k, j in enumerate(use):
                y = ("wire", v, k)
                step(("literal", v, k), x, ("clause", j), y)
                x = y
            step(("end", v), x, ("seen", v, 0), ("seen", v, 1))
            target["seen", v, 0] = target["seen", v, 1] = 1
    for j in range(m):
        step(("test", j), ("clause", j), ("gate", j), ("checked", j))
        target["clause", j] = 2
        target["checked", j] = 1
        step(("forward", j), ("gate", j),
             ("gate", j+1) if j+1 < m else ("second", 0))

    def inputs(row):
        x, _, heads = row
        return (x,) + heads
    places = sorted({v for move in actions.values() for v in inputs(move)})
    index = {v: i for i, v in enumerate(places)}
    counts = [0]*len(places)
    vals = [int(v in source) for v in places]
    moves = {}
    for tag, (v, weight, out) in actions.items():
        x, heads = index[v], tuple(index[p] for p in out)
        vals[x] -= weight
        counts[x] += weight
        for h in heads:
            vals[h] += 1
            counts[h] += 1
        moves[tag] = x, weight, heads
    finish = tuple(target.get(v, 0) for v in places)
    assert tuple(vals) == finish and max(counts) <= 4
    return tuple(int(v in source) for v in places), finish, moves


def fire(s, a, cap=2):
    x, weight, heads = a
    if s[x] < weight or any(s[i] >= cap for i in heads):
        return None
    y = list(s)
    y[x] -= weight
    for v in heads:
        y[v] += 1
    return tuple(y)


def replay(n, clauses, assignment, board):
    x, t, moves = board
    todo = moves.copy()

    def do(tag):
        nonlocal x
        x = fire(x, todo.pop(tag))
        assert x is not None

    def run(v):
        k = 0
        for j, row in enumerate(clauses):
            for lit in row:
                if lit == v:
                    do(("literal", v, k))
                    k += 1
                    if ("test", j) in todo:
                        do(("test", j))
        do(("end", v))

    for i in range(n):
        do(("first", i))
    for v in assignment:
        run(v)
    for j in range(len(clauses)):
        do(("forward", j))
    for i in range(n):
        do(("second", i))
    for v in assignment:
        run(-v)
    assert x == t and not todo


def reachable(board, cap):
    # 手の使用済み印、制御の順、変数の選択を一切与えない。
    x, t, moves = board

    sinks = set(range(len(t))) - {v for v, _, _ in moves.values()}

    @cache
    def visit(s):
        if any(s[i] > t[i] for i in sinks):
            return False
        if s == t:
            return True
        for a in moves.values():
            y = fire(s, a, cap)
            if y is not None and visit(y):
                return True
        return False

    # 終点を超える捨て場のある状態を除けば、各検査は高々一回で、
    # 制御列も一周しかできない。残った状態に有向閉路はない。
    ans = visit(x)
    visit.cache_clear()
    return ans


def run(n, formulas):
    yes = no = tests = 0
    for clauses in formulas:
        board = build(n, clauses)
        sat = False
        for signs in product((1, -1), repeat=n):
            values = tuple(i*j for i, j in enumerate(signs, 1))
            if all(set(row).intersection(values) for row in clauses):
                sat = True
                replay(n, clauses, values, board)
                yes += 1
        if not sat:
            assert not reachable(board, 2)
            assert not reachable(board, 1000)
            no += 1
        tests += 1
    print(n, tests, yes, no, flush=True)


if __name__ == "__main__":
    def family(n, bound):
        lits = [j for i in range(1, n+1) for j in (i, -i)]
        opts = list(combinations_with_replacement(lits, 3))
        for k in range(1, bound+1):
            yield from combinations_with_replacement(opts, k)

    run(1, family(1, 4))
    run(2, family(2, 3))
    # 各二変数節の先頭のリテラルを二回書いて三リテラルにする。
    run(2, [tuple((a, a, b) for a in (1, -1) for b in (2, -2))])
