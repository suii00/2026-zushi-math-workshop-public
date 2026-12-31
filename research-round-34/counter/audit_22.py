"""根付き木のマッチング数分布を求め、22点の128区間の集計を点検する。"""

import sys
from collections import Counter
from math import comb


def extend(parts, size, matching, types, limit):
    """同じ点数とマッチング数を持つ子木の種類を多重集合に加える。"""
    result = Counter()
    for (a, b), count in parts.items():
        for copies in range((limit - a) // size + 1):
            ways = comb(types + copies - 1, copies)
            result[a + copies * size, b + copies * matching] += count * ways
    return result


def distribution(n):
    # 子の頂点数・子のマッチング数の和で分類した根付き森。
    # forced では、最大マッチングが必ず根を覆う木だけを子にする。
    all_forests = forced = Counter({(0, 0): 1})
    for size in range(1, n + 1):
        exposed, matched = Counter(), Counter()
        for (a, b), count in all_forests.items():
            if a != size - 1:
                continue
            u = forced[a, b]
            assert u <= count
            exposed[b] += u
            matched[b + 1] += count - u
        trees = exposed + matched
        if size == n:
            return trees
        for m, types in trees.items():
            all_forests = extend(all_forests, size, m, types, n - 1)
        for m, types in matched.items():
            if types:
                forced = extend(forced, size, m, types, n - 1)
    raise ValueError("empty tree")


def audit(total, skipped):
    data = {}
    for line in sys.stdin:
        n, label, num, trees, cases, skip, depth, trials, states = line.split()
        part, parts = map(int, label.split("/"))
        assert int(n) == 22 and int(num) == total and parts == 128
        assert 0 <= part < parts and part not in data
        trees, cases, skip, depth, trials, states = map(
            int, (trees, cases, skip, depth, trials, states))
        assert trees == total // parts + (part < total % parts)
        assert 0 < trees <= cases and 0 <= skip <= cases
        assert 0 <= depth <= comb(22, 2) - 21 and 0 < trials <= states
        data[part] = trees, cases, skip, depth, trials, states
    assert set(data) == set(range(128))
    columns = list(zip(*data.values()))
    combined = [max(v) if i == 3 else sum(v) for i, v in enumerate(columns)]
    trees, cases, removed, *_ = combined
    assert trees == total
    assert skipped <= removed <= skipped + cases - trees
    print("verified", len(data), *combined)


def main():
    if not __debug__:
        raise RuntimeError("assertions are required")
    t = distribution(22)
    print("matching", *[t[j] for j in range(1, 12)])
    print("total", t.total())
    if sys.argv[1:] == ["numbers"]:
        return
    if len(sys.argv) != 1:
        raise SystemExit("expected no argument or numbers")
    audit(t.total(), t[9])


if __name__ == "__main__":
    main()
