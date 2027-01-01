"""十一点から二辺を取り外して七点に折り畳み、残った割当てを直接検査する。"""

from collections import defaultdict
from functools import cache
from itertools import combinations, islice, product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_nine_both import (
    FLAGS, STRONG, check_roles, cores, induced, label, patterns, rooted, seven_misses,
)
from check_six import bits


def nine_inside(g):
    """入口を避けた一辺の削除で、九点の因子臨界部分が残るか。"""
    @cache
    def perfect(s):
        if s == 0:
            return True
        x = s & -s
        return any(perfect(s ^ x ^ y) for y in bits(s & g[x.bit_length()-1]))

    for a, b in combinations(range(1, 11), 2):
        if g[a] >> b & 1:
            s = 2047 ^ (1 << a) ^ (1 << b)
            if all(perfect(s ^ z) for z in bits(s)):
                return True
    return False


def cuts(g, shapes):
    """二辺を一枝または二枝として残る七点に付ける。"""
    edges = [(a, b) for a, b in combinations(range(1, 11), 2) if g[a] >> b & 1]
    for (a, b), (c, d) in combinations(edges, 2):
        if len({a, b, c, d}) != 4:
            continue
        old = [v for v in range(11) if v not in (a, b, c, d)]
        h = induced(g, old)
        if min(h) == 0:
            continue
        shape, order = label(h, 0)
        if shape not in shapes:
            continue
        back = tuple(old[i] for i in order)
        assert back[0] == 0 and induced(g, back) == shape
        left = {v for v in old if (g[a] | g[b]) >> v & 1}
        right = {v for v in old if (g[c] | g[d]) >> v & 1}
        if (g[a] | g[b]) & ((1 << c) | (1 << d)):
            for z in sorted(left | right):
                yield shape, back, (z,)
        else:
            for z, t in product(sorted(left), sorted(right)):
                yield shape, back, tuple(sorted({z, t}))


def project_misses(misses):
    @cache
    def project(shape, changed):
        # 入口の群は検査の後で付ける。他の接点は全て非空の群に変わる。
        return {tuple(row[i] for i in range(6) if i not in changed)
                for row in misses[shape] if all(row[i] != 7 for i in changed)}
    return project


def remaining(cut_list, project):
    """三ビットずつ詰めた割当てを、共通する座標で結合する。"""
    relations = {}
    for shape, back, sites in cut_list:
        changed = tuple(i for i, x in enumerate(back[1:]) if x in sites)
        axes = tuple(x for x in back[1:] if x not in sites)
        relations[shape, changed, axes] = project(shape, changed)
    assert relations
    known = set()
    steps = []
    while relations:
        def cost(key):
            return len(relations[key]) * 8**(6-len(set(key[2]) & known))

        key = min(relations, key=cost)
        axes = key[2]
        old = [x for x in axes if x in known]
        new = [x for x in axes if x not in known]
        table = defaultdict(list)
        for row in sorted(relations.pop(key)):
            prefix = sum(row[axes.index(x)] << (3*(x-1)) for x in old)
            suffix = sum(row[axes.index(x)] << (3*(x-1)) for x in new)
            table[prefix].append(suffix)
        mask = sum(7 << (3*(x-1)) for x in old)
        steps.append((mask, table))
        known.update(new)

    unused = sorted(set(range(1, 11)) - known)
    tails = [sum(v << (3*(x-1)) for x, v in zip(unused, vals, strict=True))
             for vals in product(range(8), repeat=len(unused))]

    def visit(i, code):
        if i == len(steps):
            for tail in tails:
                yield code | tail
            return
        mask, table = steps[i]
        for suffix in table.get(code & mask, ()):
            yield from visit(i+1, code | suffix)
    return visit(0, 0)


def direct(directory):
    cpp = Path(__file__).with_name("check_nine_both.cpp")
    exe = directory / "eleven"
    run(["c++", *FLAGS, "-DZUSHI_ELEVEN", str(cpp), "-o", str(exe)], check=True)
    lines = []
    for opts in STRONG:
        lines.append(str(len(opts)))
        lines.extend(f"{d} {s}" for d, s in opts)

    def inspect(g, rows):
        assert len(g) == 11 and len(rows) == len(set(rows))
        assert all(0 <= code < 8**10 for code in rows)
        entries = [" ".join(map(str, g)), str(len(rows)), *map(str, rows)]
        report = run([str(exe)], input="\n".join(lines + entries) + "\n",
                     text=True, capture_output=True, check=True)
        output = report.stdout.splitlines()
        assert output[-1] == f"checked {len(rows)}"
        assert all(s.startswith("miss ") for s in output[:-1])
        return [int(s.split()[1]) for s in output[:-1]]
    return inspect


def retry(inspect, g, rows):
    """未解決の列だけを入口固定の逆順とその巡回置換で調べ直す。"""
    for k in range(10):
        if not rows:
            return
        order = [0] + list(range(10-k, 0, -1)) + list(range(10, 10-k, -1))
        assert order[0] == 0 and sorted(order) == list(range(11))
        back = {sum((code >> (3*(x-1)) & 7) << (3*i)
                    for i, x in enumerate(order[1:])): code for code in rows}
        assert len(back) == len(rows)
        rows = [back[x] for x in inspect(induced(g, order), list(back))]
    assert not rows, (g, len(rows), rows[:3])


def main(directory):
    check_roles(directory)
    core = cores()
    graphs = sorted({rooted(induced(g, [p]+[x for x in range(11) if x != p]))
                     for g in core[11] for p in range(11)})
    hard = [g for g in graphs if not nine_inside(g)]
    assert (len(core[11]), len(graphs), len(hard)) == (72, 448, 26)
    labels = patterns(core)
    lists = {g: list(cuts(g, labels)) for g in hard}
    shapes = {shape for each in lists.values() for shape, _, _ in each}
    project = project_misses(seven_misses(directory, shapes))
    inspect = direct(directory)
    total = 0
    for j, g in enumerate(hard, 1):
        codes = remaining(lists[g], project)
        unresolved = []
        while rows := list(islice(codes, 65536)):
            total += len(rows)
            unresolved.extend(inspect(g, rows))
        retry(inspect, g, unresolved)
        print("graph", j, "of", len(hard), "cumulative tests", total, flush=True)
    assert total == 15034292
    print("cores, rooted, direct, tests, misses", len(core[11]), len(graphs),
          len(hard), total, 0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    with TemporaryDirectory() as folder:
        main(Path(folder))
