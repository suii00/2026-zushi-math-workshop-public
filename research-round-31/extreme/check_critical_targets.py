"""指定独立集合への手順を五点と十点の節の上で合成する。"""

from collections import deque
from functools import cache
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
from check_square_extensions import (
    BLOCKS, OTHER_GROUPS, PREFIX, check_blocks, check_groups, shuffles, tables,
)

# 十点の節を扱う間だけ、旧十七語以外の二語も許す。
ALLOWED = PREFIX | {"DDU", "UDU"}


def extra(words):
    return 1, 1, {word: 2 for word in words.split()}


def bounds():
    one = list(tables(BLOCKS)) + [extra("DD U UL DL DU UCU UD DUC UCD UCC DUCD UCLU")]
    groups = one + list(tables(OTHER_GROUPS)) + [
        extra("DU UD DD UC UCLU U DUCD UCU UCD D UCL"),
        extra("U D UCUC UCU DD DU UD DC DUCD UCD UL DUC UCC UCLU"),
        extra("U DUCD UCUC DUC UCD UCU DD UD UCLU UL UCC"),
    ]
    return one, groups


def rules(allowance):
    """根 x と隣点 v。v の先に左右二群がある。"""
    start = (3, "", "", "")
    todo = deque([start])
    costs = {start: 0}
    while todo:
        state = todo.popleft()
        m, w, a, b = state

        def add(mask, s=w, left=a, right=b, price=0):
            if not {s, left, right} <= ALLOWED:
                return
            key = (mask, s, left, right)
            cost = costs[state] + price
            if key not in costs or cost < costs[key]:
                costs[key] = cost
                todo.append(key)

        if m & 1:
            add(m - 1, w+"D", price=1)
            add(m ^ 3, w+("U" if m & 2 else "L"), price=1)
        else:
            add(m + 1, w+"C")
        if m & 2:
            add(m - 2, left=a+"L")
            add(m - 2, right=b+"L")
            add(m - 2, left=a+"D", right=b+"C")
            add(m - 2, left=a+"C", right=b+"D")
            e = "C" if m & 1 else "D"
            add(m ^ 3, left=a+e, price=m & 1)
            add(m ^ 3, right=b+e, price=m & 1)
        else:
            add(m + 2, left=a+"U")
            add(m + 2, right=b+"U")
    targets = {0: [], 1: [], 2: []}
    for (m, w, a, b), price in costs.items():
        if not all((w, a, b)):
            continue
        for t in targets:
            if m & t == m:
                targets[t].append((w, a, b, allowance - t.bit_count() - price))
    return targets


def weaker(a, b):
    return (a[:2] == b[:2] and all(w in b[2] and v <= b[2][w] for w, v in a[2].items()))


def save(family, b):
    if not any(weaker(a, b) for a in family):
        family[:] = [a for a in family if not weaker(b, a)]
        family.append(b)


def improve(record, word, gain):
    # 余裕が二を超えた分は捨てる。負の欄も残す。
    if word not in record or gain > record[word]:
        record[word] = min(2, gain)


def join(children, allowance):
    out = []
    for t, cases in rules(allowance).items():
        for (r, p, x), (s, q, y) in product(children, repeat=2):
            if t & 2 and (r or s):
                continue
            z = {}
            for w, a, b, gain in cases:
                if a in x and b in y:
                    improve(z, w, x[a] + y[b] + gain)
            save(out, (t & 1, int(p or q or not t), z))
    return out


@cache
def shorten(w):
    """旧検査の UL、LU の消去を十九語に使う。"""
    result = {w} if w and w in ALLOWED else set()
    for i in range(len(w)-1):
        if w[i:i+2] not in ("UL", "LU"):
            continue
        occupied = w[i] == "L"
        before = i > 0 and (w[i-1] == "U") == occupied
        after = i+2 < len(w) and (w[i+2] != "U") == occupied
        if before or after:
            result.update(shorten(w[:i] + w[i+2:]))
    return result


@cache
def together(a, b):
    return set().union(*(shorten(w) for w in shuffles(a, b)))


def two_arms(arms):
    out = []
    for (r, p, x), (s, q, y) in product(arms, repeat=2):
        z = {}
        for a, b in product(x, y):
            for w in together(a, b):
                improve(z, w, x[a] + y[b])
        # 二本が標準なので、本数の理由だけで厳密不等号を付けない。
        save(out, (r | s, p | q, z))
    return out


def check():
    one, groups = bounds()
    for _, flag, row in one:
        assert max(row.values()) >= flag
    check_groups(one, groups)
    print("blocks", len(one), "groups", len(groups), "merges", len(one) * len(groups))
    print("leaves", check_blocks(one, groups, True, True))
    for diagonal in (False, True):
        print("square", diagonal, "checks", check_blocks(one, groups, diagonal, False))
    arms = join(one, 2)
    pairs = two_arms(arms)
    center = join(pairs, 4)
    for row in center:
        assert any(weaker(a, row) for a in one)
    print("arms", len(arms), "two_arms", len(pairs), "center", len(center))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check()
