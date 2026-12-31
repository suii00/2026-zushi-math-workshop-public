"""23点の各分割の集計を根付き木の独立計数と照合する。"""

import sys
from math import comb

from audit_22 import distribution


N = 23
PARTS = 1024
UC_PARTS = {262, 487}


def audit(total, matching_nine, count):
    rows = {}
    for line in sys.stdin:
        n, label, num, trees, cases, skip, depth, trials, states = line.split()
        part, parts = map(int, label.removesuffix("+UC").split("/"))
        suffix = "+UC" if part in UC_PARTS else ""
        assert label == f"{part}/{PARTS}{suffix}"
        assert int(n) == N and int(num) == total and parts == PARTS
        assert 0 <= part < count and part not in rows
        trees, cases, skip, depth, trials, states = map(
            int, (trees, cases, skip, depth, trials, states))
        assert trees == total // parts + (part < total % parts)
        assert 0 < trees <= cases and 0 <= skip <= cases
        assert 0 <= depth <= comb(N, 2) - (N - 1) and 0 < trials <= states
        rows[part] = trees, cases, skip, depth, trials, states
    assert set(rows) == set(range(count))
    columns = list(zip(*rows.values()))
    combined = [max(v) if i == 3 else sum(v) for i, v in enumerate(columns)]
    trees, cases, removed, *_ = combined
    assert trees == (total // PARTS) * count + min(count, total % PARTS)
    # 追加区間が全て除外された場合と、未検査の木が全て除外される場合。
    assert removed - (cases - trees) <= matching_nine <= removed + (total - trees)
    print("verified" if count == PARTS else "prefix", count, *combined)


def main():
    if not __debug__:
        raise RuntimeError("assertions are required")
    t = distribution(N)
    print("matching", *[t[j] for j in range(1, N // 2 + 1)])
    print("total", t.total())
    if sys.argv[1:] == ["numbers"]:
        return
    if len(sys.argv) == 1:
        count = PARTS
    elif len(sys.argv) == 3 and sys.argv[1] == "prefix":
        count = int(sys.argv[2])
        assert 1 <= count < PARTS
    else:
        raise SystemExit("expected no argument, numbers, or prefix COUNT")
    audit(t.total(), t[9], count)


if __name__ == "__main__":
    main()
