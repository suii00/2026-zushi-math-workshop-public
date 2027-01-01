"""七点に二点を折り畳む検査と、残る九点の入口別の検査。"""

from functools import cache
from itertools import combinations, product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_seven_both import GROUP, children, cores, forward, groups, label, source
from check_any_ports import ROLES, forms

FLAGS = ["-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror", "-pedantic"]

# Each pair is a digit in GROUP and its half-unit score. Digit 11 is the empty word.
STRONG = (
    ((1, 0),),
    ((4, 0), (3, 0), (6, 0), (5, 0), (2, -1)),
    ((7, 2), (2, 1)),
    ((4, 1), (1, -1), (3, -1), (0, -1), (2, -1), (7, -1), (5, -1)),
    ((2, 1), (1, -1), (0, -1), (4, -1), (3, -1), (7, -1), (6, -1)),
    ((0, 1), (1, -1), (2, -1)),
    ((4, 0), (0, 0), (2, 0), (7, 0), (5, 0)),
    ((11, 0),),
)


def check_roles(directory):
    assert GROUP == ("D", "U", "UC", "UD", "UL", "DC", "DD", "UCU")
    code = forward()
    assert code.count("{P,E,P}") == 1
    code = code.replace("{P,E,P}", "{P,A,P},{P,E,P}")
    rows = groups(children(directory, "forward", code, "E,D,A"))
    assert len(rows) == 36 and len(STRONG) == len(ROLES) == 8
    assert STRONG[-1] == ((11, 0),)
    for r in rows:
        assert any(all(r[d] >= 2*v for d, v in opts) for opts in STRONG[:-1])
    for strong, weak in zip(STRONG, ROLES, strict=True):
        scores = {GROUP[d] if d != 11 else "": v for d, v in strong}
        assert all(scores[word] >= v for word, v in weak.items())
    print("groups, roles", len(rows), len(STRONG)-1, flush=True)


def rooted(g):
    """Relabel g, keeping vertex zero first. Only identical outputs are merged."""
    def refine(classes):
        while True:
            next_classes = []
            for block in classes:
                parts = {}
                for x in block:
                    key = tuple(sum(g[x] >> y & 1 for y in group) for group in classes)
                    parts.setdefault(key, []).append(x)
                next_classes.extend(parts[key] for key in sorted(parts))
            if len(next_classes) == len(classes):
                break
            classes = next_classes
        for i, block in enumerate(classes):
            if len(block) > 1:
                return min(refine(classes[:i] + [[x], [y for y in block if y != x]]
                                  + classes[i+1:]) for x in block)
        order = [block[0] for block in classes]
        assert order[0] == 0 and sorted(order) == list(range(len(g)))
        return induced(g, order)
    return refine([[0], list(range(1, len(g)))])


def induced(g, order):
    return tuple(sum(1 << j for j, y in enumerate(order) if g[x] >> y & 1)
                 for x in order)


def nine_graphs(core):
    return sorted({rooted(induced(g, [p] + [v for v in range(9) if v != p]))
                   for g in core[9] for p in range(9)})


def patterns(core):
    closed = {label(g, p)[0] for g in core[7] for p in range(7)}
    opened = {g for _, _, splits in forms(core) for g, _, _ in splits}
    assert len(closed) == 13 and len(opened) == 49
    return closed | opened


def cuts(g, patterns7):
    """Remove one edge with both ends distinct from the entry."""
    for a, b in combinations(range(1, 9), 2):
        if not (g[a] >> b & 1):
            continue
        old = [i for i in range(9) if i not in (a, b)]
        shape, order = label(induced(g, old), 0)
        if shape not in patterns7:
            continue
        back = tuple(old[i] for i in order)
        assert back[0] == 0 and induced(g, back) == shape
        for z in old:
            if (g[a] | g[b]) >> z & 1:
                yield shape, back, z


def seven_misses(directory, shapes):
    # Keep the previous seven-role table, including folded branches (type A).
    cpp, exe = directory / "seven.cpp", directory / "seven"
    cpp.write_text(source(), encoding="utf-8")
    run(["c++", *FLAGS, str(cpp), "-o", str(exe)], check=True)
    words = ("D", "U", "UC", "UD", "UL", "UCU", "")
    lines = []
    for row in ROLES:
        lines.append(str(len(row)))
        lines.extend(f"{words.index(w)} {score}" for w, score in row.items())
    result = {}
    for i, g in enumerate(sorted(shapes), 1):
        data = "\n".join(lines + ["1", " ".join(map(str, g))]) + "\n"
        report = run([str(exe)], input=data, text=True, capture_output=True, check=True)
        count, *codes = map(int, report.stdout.split())
        assert count == len(codes) == len(set(codes))
        assert all(0 <= x < 8**6 for x in codes)
        result[g] = [tuple(x >> (3*j) & 7 for j in range(6)) for x in codes]
        if i % 10 == 0 or i == len(shapes):
            print("seven", i, "of", len(shapes), flush=True)
    return result


def project_misses(misses):
    @cache
    def project(shape, changed):
        # When changed == -1 the additional branch is at the entry itself.
        return {tuple(row[i] for i in range(6) if i != changed)
                for row in misses[shape] if changed < 0 or row[changed] != 7}
    return project


def remaining(cut_list, project):
    """Intersect all necessary relations by joining equal coordinates."""
    relations = []
    for shape, back, z in cut_list:
        axes = [x for x in back[1:] if x != z]
        relations.append((axes, project(shape, back.index(z)-1)))
    assert relations
    known = set()
    steps = []
    while relations:
        def cost(i):
            axes, rows = relations[i]
            return len(rows) * 8**(6-len(set(axes) & known))

        axes, rows = relations.pop(min(range(len(relations)), key=cost))
        old = [x for x in axes if x in known]
        new = [x for x in axes if x not in known]
        table = {}
        for row in rows:
            key = tuple(row[axes.index(x)] for x in old)
            table.setdefault(key, []).append(tuple(row[axes.index(x)] for x in new))
        steps.append((old, new, table))
        known.update(new)
    unused = sorted(set(range(1, 9)) - known)
    values = [0]*9

    def visit(level):
        if level == len(steps):
            for tail in product(range(8), repeat=len(unused)):
                for x, v in zip(unused, tail, strict=True):
                    values[x] = v
                yield sum(values[x] << (3*(x-1)) for x in range(1, 9))
            return
        old, new, table = steps[level]
        for row in table.get(tuple(values[x] for x in old), ()):
            for x, v in zip(new, row, strict=True):
                values[x] = v
            yield from visit(level+1)
    return list(visit(0))


def direct(directory):
    cpp = Path(__file__).with_suffix(".cpp")
    exe = directory / "nine"
    run(["c++", *FLAGS, str(cpp), "-o", str(exe)], check=True)
    lines = []
    for opts in STRONG:
        lines.append(str(len(opts)))
        lines.extend(f"{d} {s}" for d, s in opts)

    def run_one(g, rows):
        assert len(rows) == len(set(rows))
        assert all(0 <= code < 8**8 for code in rows)
        if not rows:
            return []
        entries = [" ".join(map(str, g)), str(len(rows)), *map(str, rows)]
        report = run([str(exe)], input="\n".join(lines + entries) + "\n",
                     text=True, capture_output=True, check=True)
        output = report.stdout.splitlines()
        assert output[-1] == f"checked {len(rows)}"
        assert all(s.startswith("miss ") for s in output[:-1])
        return [int(s.split()[1]) for s in output[:-1]]
    return run_one


def main(directory):
    check_roles(directory)
    core = cores()
    graphs = nine_graphs(core)
    assert len(core[9]) == 17 and len(graphs) == 70
    labels = patterns(core)
    lists = {g: list(cuts(g, labels)) for g in graphs}
    shapes = {shape for cut_list in lists.values() for shape, _, _ in cut_list}
    assert len(shapes) == 44
    project = project_misses(seven_misses(directory, shapes))
    inspect = direct(directory)
    count = total = 0
    for g in graphs:
        rows = remaining(lists[g], project)
        count += bool(rows)
        total += len(rows)
        missing = inspect(g, rows)
        assert not missing, (g, len(missing), missing[:3])
    assert (count, total) == (66, 516249)
    print("cores, rooted, direct, tests, misses", len(core[9]), len(graphs), count, total, 0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    with TemporaryDirectory() as folder:
        main(Path(folder))
