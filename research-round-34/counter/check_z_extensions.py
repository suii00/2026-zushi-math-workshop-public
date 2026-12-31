"""二点 x,v に二つ以上の子と任意の辺を足す場合の二価格を調べる。"""

from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "research-round-31" / "extreme"))
from check_critical_targets import bounds, rules
from check_critical_edges import GOOD, IN, NORMAL, arm, below, encode, initial, seed


def mix(gains):
    """各語の Q-h が gains 以上。二語までの等確率の混合で平均 c≦Q を示す。"""
    # 使う語を四文字以下に絞っても足りる。
    candidates = sorted(w for w in gains if len(w) <= 4)
    for length in range(1, 3):
        for row in combinations_with_replacement(candidates, length):
            w = "".join(row)
            p = w.count("C") - w.count("D")
            k = w.count("C") - w.count("U") + w.count("L")
            q = 2 * k - p
            if p <= 0 and q <= 0 and k + sum(gains[a] for a in row) >= 0:
                return length
    raise AssertionError(gains)


def restricted():
    """第一子と残りの群。終点は指定した J に含める。"""
    one, groups = bounds()
    assert len(one) == 13 and len(groups) == 31
    outcomes = Counter()
    for t, cases in rules(2).items():
        for (r, p, x), (s, q, y) in product(one, groups):
            if t == 2 and (r or s):
                continue
            if not (p or q or not t):
                assert t == 1
                outcomes[0] += 1
                continue
            gains = {}
            for word, a, b, extra in cases:
                if a in x and b in y:
                    v = x[a] + y[b] + extra
                    if word not in gains or v > gains[word]:
                        gains[word] = v
            outcomes[mix(gains)] += 1
    assert outcomes[0] == 1 and outcomes.total() == 856
    print("targets", *[outcomes[k] for k in range(3)])


def with_normal(record):
    """手数は両子の目標和との差。小文字が残るときは追加接続点で使う。"""
    gains = {w: 1 - h for w, h in arm().items()}
    for word, h in record.items():
        w = word.upper()
        if w not in gains or 1 - h > gains[w]:
            gains[w] = 1 - h
    return mix(gains)


def improvements():
    """基礎盤の唯一の最大独立集合 I を保ったまま追加辺を使う。"""
    rows = initial()
    rows.update({"in": below(rows, True), "out": below(rows, False)})
    assert len(rows) == 11 and len(IN) == 6
    outcomes = Counter()

    # 子の内部で D, U, UC のどれか一つが一手安くなった。
    for cheap in sorted(GOOD):
        child = {w: -int(w == cheap) for w in NORMAL}
        outcomes["child", with_normal(arm(child, resolved=True))] += 1

    # 二つの子を結ぶ辺。両端が I にある場合は除く。
    for i, j in product(rows, repeat=2):
        if i in IN and j in IN:
            continue
        z = arm(encode(rows[i]), encode(rows[j]))
        outcomes["siblings", with_normal(z)] += 1

    for name, row in rows.items():
        # x は I に入る。v と子の根の辺は既存。v と子の h の辺は別扱い。
        for i in range(2):
            if i == 0 and name in IN:
                continue
            if i == 1 and name in ("0", "x", "2"):
                continue
            z = arm(encode(row), endpoint=i)
            outcomes["central", with_normal(z)] += 1

    # v と子の h の辺が許されないのは、その子に wh もあるとき。
    for leaf in (False, True):
        z = arm(encode(seed(True, leaf, 2)), endpoint=1)
        outcomes["central", with_normal(z)] += 1

    # x のほかに一つの接続点を追加した場合。
    for row in rows.values():
        outcomes["contacts", with_normal(arm(encode(row)))] += 1
    outcomes["contacts", with_normal(arm(endpoint=1))] += 1

    for case, size in (("child", 3), ("siblings", 85), ("central", 15), ("contacts", 12)):
        values = [outcomes[case, k] for k in range(1, 3)]
        assert sum(values) == size
        print(case, *values)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    restricted()
    improvements()
