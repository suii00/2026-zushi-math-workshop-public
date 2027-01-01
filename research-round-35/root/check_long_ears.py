"""問題13。奇数長の道の両端を使い、非完全な七点以上で両局に加点する。"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, permutations
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_nine_both import (
    FLAGS, GROUP, ROLES, STRONG, children, cores, forward, groups, induced, label,
    seven_misses,
)
from check_fan import CHILD, rules
from check_six import bits


def transitions(directory):
    """元の群を覆う番号と、枝を一本追加した後の番号を対応させる。"""
    code = forward()
    assert code.count("{P,E,P}") == 1
    code = code.replace("{P,E,P}", "{P,A,P},{P,E,P}")
    base = children(directory, "forward", code, "E,D,A")
    lower = groups(base)
    merge = rules()
    assert len(base) == 49 and len(lower) == 36
    assert GROUP == ("D", "U", "UC", "UD", "UL", "DC", "DD", "UCU")
    assert len(STRONG) == len(ROLES) == 8 and STRONG[-1] == ((11, 0),)
    for strong, weak in zip(STRONG, ROLES, strict=True):
        scores = {GROUP[d] if d != 11 else "": s for d, s in strong}
        assert all(scores[word] >= s for word, s in weak.items())

    def number(row):
        if row is None:
            return 7
        for i, opts in enumerate(STRONG[:-1]):
            if all(row[d] >= 2*s for d, s in opts):
                return i
        raise AssertionError(row)

    result = [set() for _ in range(8)]
    for row in lower + [None]:
        for child in base:
            if row is None:
                new = tuple(child[CHILD.index(w)] for w in GROUP)
            else:
                new = tuple(max(row[i] + child[j] for i, j in pairs) for pairs in merge)
            result[number(row)].add(number(new))
    table = tuple(tuple(sorted(z)) for z in result)
    assert all(z and max(z) < 7 for z in table)
    print("transitions", *("".join(map(str, z)) for z in table), flush=True)
    return table


def cases(core):
    for k in (1, 3, 5, 7):
        for h in core[k]:
            autos = [order for order in permutations(range(k)) if induced(h, order) == h]
            for p in range(k):
                for a, b in combinations_with_replacement(range(k), 2):
                    if (p, a, b) == min((z[p], *sorted((z[a], z[b]))) for z in autos):
                        yield h, p, a, b


def smaller(h, p, a, b):
    """小さい旧部分から、同じ新点列を含むもっと長い道を取れるか。"""
    @cache
    def perfect(s):
        if s == 0:
            return True
        x = s & -s
        return any(perfect(s ^ x ^ y) for y in bits(h[x.bit_length()-1] & s))

    def paths(x, unused, old):
        # x から old へ至る単純路を取り、その後も未使用の点を返す。
        if x & old:
            yield unused
        elif x & unused:
            rest = unused ^ x
            for y in bits(h[x.bit_length()-1] & (old | rest)):
                yield from paths(y, rest, old)

    full = (1 << len(h))-1
    for old in range(1, full):
        if not (old >> p & 1 and old.bit_count() % 2):
            continue
        if not all(perfect(old ^ x) for x in bits(old)):
            continue
        if a == b and not (old >> a & 1):
            continue
        for after_a in paths(1 << a, full ^ old, old):
            for rest in paths(1 << b, after_a, old):
                if len(h)-rest.bit_count() >= 3 and perfect(rest):
                    return True
    return False


def large_label(g, p):
    """入口を先頭に置く。分割の細分化は直接探索の順序を決めるためだけ。"""
    def refine(classes):
        while True:
            updated = []
            for block in classes:
                parts = defaultdict(list)
                for x in block:
                    parts[tuple(sum(g[x] >> y & 1 for y in c) for c in classes)].append(x)
                updated.extend(parts[key] for key in sorted(parts))
            if len(classes) == len(updated):
                break
            classes = updated
        for i, block in enumerate(classes):
            if len(block) > 1:
                return min(refine(classes[:i] + [[x], [y for y in block if y != x]]
                                  + classes[i+1:]) for x in block)
        order = tuple(c[0] for c in classes)
        return induced(g, order), order
    return refine([[p], [x for x in range(len(g)) if x != p]])


@cache
def split(case, n, t):
    h, p, a, b = case
    k = len(h)
    assert n in (7, 9, 11) and 0 <= t <= n-k
    graph = list(h) + [0]*(n-k)
    # 左の部分を昇順、右の部分を降順に伸ばす。
    ends = []
    for x, path in ((a, range(k, k+t)), (b, range(n-1, k+t-1, -1))):
        for y in path:
            graph[x] |= 1 << y
            graph[y] |= 1 << x
            x = y
        ends.append(x)
    g, order = (label if n == 7 else large_label)(tuple(graph), p)
    assert order[0] == p and sorted(order) == list(range(n)) and induced(graph, order) == g
    return g, order, tuple(ends)


def checker(directory):
    """語の選択と通常手の探索は九点、十一点で使った検査器と共通。"""
    cpp = Path(__file__).with_name("check_nine_both.cpp")
    exes = {}
    for n in (7, 9, 11):
        exes[n] = directory / f"open{n}"
        run(["c++", *FLAGS, f"-DZUSHI_OPEN={n}", str(cpp), "-o", str(exes[n])],
            check=True)
    lines = []
    for opts in STRONG:
        lines.append(str(len(opts)))
        lines.extend(f"{d} {s}" for d, s in opts)

    def inspect(g, codes, retries):
        n = len(g)
        batch = 2048 if n == 7 else 1024
        assert 0 <= retries < n
        assert len(codes) == len(set(codes)) and all(0 <= x < 8**(n-1) for x in codes)
        for j in range(-1, retries):
            if not codes:
                break
            order = list(range(n)) if j < 0 else (
                [0]+list(range(n-1-j, 0, -1))+list(range(n-1, n-1-j, -1)))
            assert order[0] == 0 and sorted(order) == list(range(n))
            back = {sum((c >> (3*(x-1)) & 7) << (3*i)
                        for i, x in enumerate(order[1:])): c for c in codes}
            assert len(back) == len(codes)
            entries = list(back)
            graph = " ".join(map(str, induced(g, order)))
            codes = []
            for i in range(0, len(entries), batch):
                block = entries[i:i+batch]
                data = lines + [graph, str(len(block)), *map(str, block)]
                report = run([str(exes[n])], input="\n".join(data)+"\n", check=True,
                             text=True, capture_output=True)
                output = report.stdout.splitlines()
                assert output[-1] == f"checked {len(block)}"
                assert all(s.startswith("miss ") for s in output[:-1])
                codes.extend(back[int(s.split()[1])] for s in output[:-1])
        return codes
    return inspect


def narrow_seven(directory, todo, inspect):
    shapes = {split(case, 7, t)[0] for case in todo for t in range(8-len(case[0]))}
    misses = seven_misses(directory, shapes)
    total = sum(map(len, misses.values()))
    for g, rows in misses.items():
        codes = [sum(v << (3*i) for i, v in enumerate(row)) for row in rows]
        left = inspect(g, codes, 0)
        misses[g] = [tuple(c >> (3*i) & 7 for i in range(6)) for c in left]
    print("seven shapes, before, after", len(shapes), total, sum(map(len, misses.values())),
          flush=True)
    return misses


def candidates(case, misses, table):
    """旧点、右の遠い方から近い方、左の近い方から遠い方の順で番号を並べる。"""
    h, p, _, _ = case
    k = len(h)
    old = [x for x in range(k) if x != p]
    rows = []
    for t in range(8-k):
        g, order, ends = split(case, 7, t)
        pos = old + list(range(k+t, 7)) + list(range(k, k+t))
        indices = [order.index(v)-1 for v in pos]
        assert sorted(indices) == list(range(6))
        # 同じ切り方で中央を左、右のどちらに付けても未決になり得る列。
        both = None
        for z in ends:
            possible = set()
            for failure in misses[g]:
                row = tuple(failure[i] for i in indices)
                if z == p:
                    possible.add(row)
                else:
                    index = pos.index(z)
                    for v in range(8):
                        if row[index] in table[v]:
                            possible.add(row[:index]+(v,)+row[index+1:])
            both = possible if both is None else both & possible
        assert both is not None
        if t == 0:
            rows = sorted(both)
        else:
            # 右の最遠点を一つ外し、左を一つ伸ばすと五点が共通する。
            last = defaultdict(list)
            for row in sorted(both):
                last[row[:-1]].append(row[-1])
            rows = [row+(v,) for row in rows
                    for v in last.get(row[:k-1]+row[k-1+t:], ())]
        if not rows:
            break
    return rows


def test_split(case, rows, right, n, t, table, inspect, retries):
    """現在の候補の同じ射影は一度だけ調べ、未決なら全ての元の列を残す。"""
    if not rows:
        return []
    h, p, _, _ = case
    k = len(h)
    g, order, ends = split(case, n, t)
    old = [x for x in range(k) if x != p]
    left = len(rows[0])-len(old)-right
    assert t <= left and n-k-t <= right
    # 番号を変えるのは中央を付け直す一か所だけ。
    positions = (old + list(range(k+t, n)) + list(range(k, k+t)))
    columns = (list(range(k-1)) + list(range(k-1+right-(n-k-t), k-1+right))
               + list(range(k-1+right, k-1+right+t)))
    assert len(positions) == len(columns) == n-1
    indices = [columns[positions.index(v)] for v in order[1:]]
    assert len(set(indices)) == n-1 and all(0 <= x < len(rows[0]) for x in indices)
    for z in ends:
        changed = order.index(z)-1
        origins = defaultdict(list)
        for i, row in enumerate(rows):
            code = sum(row[x] << (3*j) for j, x in enumerate(indices) if j != changed)
            if changed < 0:
                origins[code].append(i)
            else:
                for new in table[row[indices[changed]]]:
                    origins[code | (new << (3*changed))].append(i)
        missing = inspect(g, list(origins), retries)
        keep = {i for code in missing for i in origins[code]}
        rows = [rows[i] for i in sorted(keep)]
        if not rows:
            break
    return rows


def verify(case, rows, table, inspect):
    k = len(case[0])
    reach = 7-k
    assert all(len(row) == k-1+2*reach for row in rows)
    # 両側とも既知の範囲だけで切り出せる場合。
    for n in (9, 11):
        for t in range(n-k-reach, reach+1):
            rows = test_split(case, rows, reach, n, t, table, inspect, 1)
    # 右を一つ伸ばしてから左を一つ伸ばし、新たに切り出せる核を使う。
    for length in range(reach+1, 12-k):
        if not rows:
            return
        rows = [row[:k-1]+(v,)+row[k-1:] for row in rows for v in range(8)]
        for n in (9, 11):
            if length <= n-k < 2*length:
                rows = test_split(case, rows, length, n, n-k-length, table, inspect, 1)
        rows = [row+(v,) for row in rows for v in range(8)]
        for n in (9, 11):
            if length <= n-k <= 2*length:
                rows = test_split(case, rows, length, n, length, table, inspect, 1)
    # 残った列だけ、探索順を増やして同じ検査を繰り返す。
    for n in (9, 11):
        for t in range(n-k+1):
            rows = test_split(case, rows, 11-k, n, t, table, inspect, n-1)
    assert not rows, (case, len(rows), rows[:3])


def main(directory):
    table = transitions(directory)
    all_cases = list(cases(cores()))
    todo = [case for case in all_cases if not smaller(*case)]
    assert Counter(len(z[0]) for z in all_cases) == {1: 1, 3: 4, 5: 25, 7: 215}
    assert Counter(len(z[0]) for z in todo) == {1: 1, 3: 2, 5: 5, 7: 15}
    print("cases, after shortening old part", len(all_cases), len(todo), flush=True)
    inspect = checker(directory)
    misses = narrow_seven(directory, todo, inspect)
    totals = Counter()
    for j, case in enumerate(todo, 1):
        rows = candidates(case, misses, table)
        k = len(case[0])
        totals[k] += len(rows)
        verify(case, rows, table, inspect)
        print("verified", j, "of", len(todo), "k", k, "after seven", len(rows), flush=True)
    print("after seven by k", *(totals[k] for k in (1, 3, 5, 7)))
    print("all open cases verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    with TemporaryDirectory() as folder:
        main(Path(folder))
