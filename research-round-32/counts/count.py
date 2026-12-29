"""有限容量の一入力系で任意の座標に射影して数える。Python 3.12。

cap は各点の正整数容量。点の番号は 0 から。
actions の各行 (p, out, m) は消費点 p (補給なら None)、全点への
出力ベクトル out、指定回数 m。消費点での出力は 0。
bounds[v] は x,t,s,r 順の閉区間 (下限, 上限) の列。
masks[v] の下位 4 ビットで、残す座標を x,t,s,r 順に指定する。
"""

from collections import Counter
from itertools import product
from math import comb


ZERO = (0, 0, 0)


def box_cumulative(box, height):
    """閉区間の直積のうち和が height 以下の整数点。"""
    k = len(box)
    h = height - sum(a for a, _ in box)
    widths = [b - a + 1 for a, b in box]
    answer = 0
    for bits in product((0, 1), repeat=k):
        left = h - sum(i * j for i, j in zip(bits, widths))
        if left >= 0:
            answer += (-1) ** sum(bits) * comb(left + k, k)
    return answer


def split(box, bound):
    """min(bound, x) が一定な区間に分ける。"""
    a, b = box
    return [(max(a, i), min(b, i if i < bound else b))
            for i in range(bound + 1) if i <= b and (i == bound or i >= a)]


def local(b, delta, bounds, mask):
    """見える座標の値を、実現できる印の集合ごとに数える。"""
    x, (t0, t1), s, (r0, r1) = bounds
    target = b + r1 - delta
    intervals = (x, (b - t1, b - t0), s, (0, r1 - r0))
    parts = [split(z, c) for z, c in zip(intervals, (1, 1, 2, 0))]
    keep = [i for i in range(4) if mask >> i & 1]
    hide = [i for i in range(4) if i not in keep]
    result = Counter()
    for seen in product(*(parts[i] for i in keep)):
        patterns = []
        ends = set()
        for rest in product(*(parts[i] for i in hide)):
            values = dict(zip(keep, seen)) | dict(zip(hide, rest))
            mark = tuple(min(c, values[i][0]) for i, c in enumerate((1, 1, 2)))
            lo = target - sum(upper for _, upper in rest)
            stop = target - sum(lower for lower, _ in rest) + 1
            patterns.append((lo, stop, mark))
            ends.update((lo, stop))
        ends = sorted(ends)
        for left, right in zip(ends, ends[1:]):
            marks = frozenset(f for lo, stop, f in patterns if lo <= left < stop)
            if not marks:
                continue
            weight = box_cumulative(seen, right - 1) - box_cumulative(seen, left - 1)
            if weight:
                if len(marks) > 1:
                    marks = marks - {ZERO}
                result[marks] += weight
    return result

def minimal(sites, edges, one):
    """零流入の極小集合。one なら零流入なしのもとで一流入の極小集合。"""
    skips = [-1]
    if one:
        skips += [i for i, (_, _, m) in enumerate(edges) if m == 1]

    def contains(block, v):
        for skip in skips:
            unseen = set(block)
            while True:
                old = len(unseen)
                for i, (p, dest, _) in enumerate(edges):
                    if i != skip and p not in unseen:
                        unseen.difference_update(dest)
                if v not in unseen:
                    break
                if len(unseen) == old:
                    return True
        return False

    candidates = set()
    for v in sites:
        if not contains(sites, v):
            continue
        block = set(sites)
        for u in sites - {v}:
            if contains(block - {u}, v):
                block.remove(u)
        candidates.add(frozenset(block))
    return [s for s in candidates if not any(t < s for t in candidates)]


def aggregate(tables, need=0):
    """互いに素な部分を合わせ、重み need 以上の印を残す。"""
    table = {frozenset([ZERO]): 1}
    for part in tables:
        temp = Counter()
        for f, n in table.items():
            for g, m in part.items():
                key = frozenset((a | d, b | e, min(2, c + h))
                                for a, b, c in f for d, e, h in g)
                temp[key] += n * m
        table = temp
    result = Counter()
    for f, n in table.items():
        key = frozenset(mark for mark in f if sum(mark) >= need)
        if key:
            result[key] += n
    return result


def count(cap, actions, bounds, masks):
    n = len(cap)
    assert n == len(bounds) == len(masks)
    assert all(b > 0 for b in cap)
    assert all(0 <= m < 16 for m in masks)
    for b, row in zip(cap, bounds):
        assert len(row) == 4 and all(0 <= i <= j for i, j in row)
        assert row[0][1] <= b and row[1][1] <= b

    active, edges = set(), []
    delta = [0] * n
    for p, out, m in actions:
        assert len(out) == n and m >= 0
        assert all(0 <= z <= b for z, b in zip(out, cap))
        assert p is None or (0 <= p < n and not out[p])
        if m:
            if p is not None:
                active.add(p)
                delta[p] -= m
            for v, z in enumerate(out):
                delta[v] += m * z
            edges.append((p, {i for i, z in enumerate(out) if z}, m))

    tables = [local(b, d, row, mask) for b, d, row, mask in zip(cap, delta, bounds, masks)]
    if not all(tables):
        return 0
    answer = 1
    for v in set(range(n)) - active:
        answer *= sum(tables[v].values())

    def region(sites, pivot=None):
        def table(v):
            if pivot is None or v > pivot:
                return tables[v]
            return {f: m for f, m in tables[v].items() if (ZERO in f) == (v < pivot)}

        rest = set(sites)
        pieces = []
        for group in minimal(sites - {pivot}, edges, True):
            pieces.append(aggregate((table(v) for v in group), 1))
            rest.difference_update(group)
        pieces.extend(table(v) for v in rest)
        return sum(aggregate(pieces, 0 if pivot is None else 2).values())

    other = set(active)
    for source in minimal(active, edges, False):
        answer *= sum(region(source, p) for p in source)
        other.difference_update(source)
    return answer * region(other)
