"""追加辺の一方を印として持ち上げ、他方と合わせて手を節約する。"""

from collections import deque
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
from check_square_equality import (
    NORMAL, WORDS, GOOD, DUAL, ancestor, lift, seed, siblings, uniform,
)


def encode(record):
    """五点の表から、小文字一つを語の中に書いた表に変換。"""
    return {w[:i] + s + w[i:]: c for (w, i, s), c in record.items()}


def decode(record):
    result = {}
    for w, cost in record.items():
        assert sum(s in DUAL for s in w) == 1
        for i, s in enumerate(w):
            if s in DUAL:
                result[w[:i] + w[i+1:], i, s] = cost
    return result


def external(x, v):
    if x:
        yield 0, v, "D", 1
        yield 0, 1-v, "U" if v else "L", 1
    else:
        yield 1, v, "C", 0


REMOVE = str.maketrans("", "", "cudl")


def join(children, marks, endpoint, cap, top):
    """二点 x,v を合成。最初の marks 個の子が一つずつ印を持つ。"""
    pending = marks + (endpoint is not None)
    assert 0 <= pending <= 2
    prefix = []
    for record in children:
        table = {}
        for w, charge in record.items():
            for i in range(len(w)+1):
                p = w[:i]
                if p not in table or charge < table[p]:
                    table[p] = charge
        prefix.append(table)

    start = (1, 1, "", ("",)*len(children), False)
    todo = deque([start])
    dist = {start: 0}
    result = {}

    def add(a, b, word, parts, used, value):
        if top:
            if word.translate(REMOVE) not in WORDS:
                return
        elif sum(s.isupper() for s in word) > 4:
            return
        estimate = value
        for tab, part in zip(prefix, parts):
            if part not in tab:
                return
            estimate += tab[part]
        # 構成だけが目的。将来の一手の重複補正を見込まず、候補を減らす。
        if estimate > cap:
            return
        key = (a, b, word, parts, used)
        if key not in dist or value < dist[key]:
            dist[key] = value
            todo.append(key)

    while todo:
        state = todo.popleft()
        x, v, w, t, done = state
        c = dist[state]
        # v は指定独立集合に入らない。x は空でも占有でもよい。
        if not v and done == bool(pending) and all(s in r for r, s in zip(children, t)):
            value = c + sum(r[s] for r, s in zip(children, t))
            if value <= cap and (w not in result or value < result[w]):
                result[w] = value
        for a, b, s, h in external(x, v):
            add(a, b, w+s, t, done, c+h)

        if not done and pending:
            if endpoint is not None:
                here = (x, v) if endpoint == 0 else (v, x)
                for a, b, s, h in external(*here):
                    if endpoint == 1:
                        a, b = b, a
                    m = s.lower()
                    if marks:
                        add(a, b, w, (t[0]+DUAL[m],)+t[1:], True, c+h-int(m in "dl"))
                    else:
                        add(a, b, w+m, t, True, c+h)
            elif marks == 1:
                for m in DUAL:
                    add(x, v, w+m, (t[0]+m,)+t[1:], True, c)
            else:
                for m in DUAL:
                    u = (t[0]+m, t[1]+DUAL[m]) + t[2:]
                    add(x, v, w, u, True, c-int(m in "dl"))

        for j, s in enumerate(t):
            def child(a, b, letter, h=0):
                add(a, b, w, t[:j]+(s+letter,)+t[j+1:], done, c+h)
            if not v:
                child(x, 1, "U")
                continue
            child(x, 0, "L")
            child(1-x, 0, "C" if x else "D", x)
            if s+"D" in prefix[j]:
                for i, u in enumerate(t):
                    if i != j and u+"C" in prefix[i]:
                        parts = list(t)
                        parts[j] += "D"
                        parts[i] += "C"
                        add(x, 0, w, tuple(parts), done, c)
    return result


def compose(children, normal, count, endpoint, resolved, top):
    marks = 0 if resolved else len(children)
    cap = (6 if marks + (endpoint is not None) == 2 else 8) if top else 3
    all_children = list(children) + [normal]*(count-len(children))
    result = join(all_children, marks, endpoint, cap, top)
    return {w: c-7 if top else c for w, c in result.items()}


def arm(*children, endpoint=None, resolved=False):
    return compose(children, {s: 0 for s in NORMAL}, 2, endpoint, resolved, False)


BASIC = {w: arm()[w] for w in ("D", "U", "UC", "DL")}


def center(*arms, endpoint=None, resolved=False):
    return compose(arms, BASIC, 4, endpoint, resolved, True)


def saving(record):
    assert any(w in GOOD and c < 0 for w, c in record.items())


def initial():
    # 0,1,2,3,4 は五点の節、x,v,a,w は十点の節。この段で同一節に印がある。
    rows = {str(i): uniform(seed(False, False, i), seed(True, True, i)) for i in range(5)}
    for i in range(2):
        rows["xv"[i]] = decode(center(endpoint=i))
        rows["aw"[i]] = decode(center(arm(endpoint=i)))
    return rows


IN = {"0", "2", "3", "x", "a", "in"}


def below(rows, inside):
    def step(row):
        return uniform(lift(row), decode(center(arm(encode(row)))))

    one = uniform(*(row for k, row in rows.items() if (k in IN) == inside))
    current = step(one)
    while True:
        new = uniform(current, step(current))
        if current == new:
            return current
        current = new


def check_blocks():
    from check_square_equality import check_extra
    # 五点の節内の辺、および節約の親への伝播を含む。
    check_extra()
    for leaf in (False, True):
        r = seed(leaf, leaf)
        assert NORMAL <= {w for (w, _, _), c in r.items() if c <= 0}
    assert NORMAL <= {w for w, c in center().items() if c <= 0}
    for word in GOOD:
        saving(center(arm({word: -1}, resolved=True), resolved=True))
    # 四本腕での追加辺。同じ腕の中の a,w はもともと隣接。
    for i in range(2):
        saving(center(arm(endpoint=1), endpoint=i))
        saving(center(arm(endpoint=1), arm(endpoint=i)))
    # 子の h に接続し、子自身に辺 wh がある場合。
    for leaf in (False, True):
        row = seed(True, leaf, 2)
        assert ancestor(4, row)
        saving(center(arm(encode(row), endpoint=1), resolved=True))


def check():
    check_blocks()
    rows = initial()
    rows.update({"in": below(rows, True), "out": below(rows, False)})
    print("profiles", len(rows), "below", len(rows["in"]), len(rows["out"]))
    marked = {name: arm(encode(record)) for name, record in rows.items()}
    counts = [0]*5
    for i, j in product(rows, repeat=2):
        if i in IN and j in IN:
            continue
        assert siblings(rows[i], rows[j])
        saving(center(arm(encode(rows[i]), encode(rows[j])), resolved=True))
        saving(center(marked[i], marked[j]))
        counts[0] += 1
    for name, row in rows.items():
        for i in "01234xvaw":
            if i in IN and name in IN:
                continue
            if i in "aw":
                saving(center(marked[name], arm(endpoint="aw".index(i))))
                counts[4] += 1
            if i in "4w" and name in ("0", "2", "x"):
                # 既存の親子辺、または子の h への接続（上で別検査）。
                continue
            if i in "01234":
                assert ancestor(int(i), row)
                counts[1] += 1
            elif i in "xv":
                saving(center(marked[name], endpoint="xv".index(i)))
                counts[2] += 1
            else:
                saving(center(arm(encode(row), endpoint="aw".index(i)), resolved=True))
                counts[3] += 1
    print("siblings_each", counts[0], "ancestor", *counts[1:])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check()
