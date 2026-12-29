"""Boundary.md の 3-SAT からの変換を小さい式で照合する。Python 3.12。"""

from itertools import combinations_with_replacement, product


def reduce_formula(clauses):
    # 出現ごとの変数と巡回含意を作る。
    occurrences = {}
    original = []
    for clause in clauses:
        row = []
        for v in clause:
            copies = occurrences.setdefault(abs(v), [])
            name = abs(v), len(copies)
            copies.append(name)
            row.append((name, v > 0))
        original.append(row)
    for copies in occurrences.values():
        if len(copies) > 1:
            for u, v in zip(copies, copies[1:] + copies[:1]):
                original.append([(u, False), (v, True)])

    vertices, paths, actions, groups = [], [], [], []

    def fresh():
        vertices.append(len(vertices))
        return vertices[-1]

    center = {}
    leaves = {}
    for copies in occurrences.values():
        for name in copies:
            points = [fresh(), fresh()]
            for truth, v in enumerate(points):
                center[name, bool(truth)] = v
                leaves[v] = []
            groups.append((points, []))
    for clause in original:
        points = []
        for name, sign in clause:
            v = fresh()
            points.append(v)
            leaves[center[name, not sign]].append(v)
        groups.append((points, []))

    for points, filler in groups:
        for v in points:
            if v not in leaves:
                continue
            row = leaves[v]
            assert len(row) <= 2
            path = row[:1] + [v] + row[1:]
            while len(path) < 4:
                path.append(fresh())
                filler.append(path[-1])
            paths.append(path)
    boundary = set(vertices)
    for points, filler in groups:
        z, a, b, c = [fresh() for _ in range(4)]
        paths.append([z, a, b, c])
        boundary.add(a)
        actions.extend([(None, (a, b), 1), (a, (b, c), 5),
                        (c, (b, a), 4), (b, (a,), 9)])
        for v in points:
            actions.extend([(a, (v,), 2), (v, (a,), 1)])
        for v in filler:
            actions.append((a, (v,), 1))
    assert sorted(v for path in paths for v in path) == vertices
    adj = [set() for _ in vertices]
    for path in paths:
        assert len(path) == 4 and boundary.intersection(path)
        for a, b in zip(path, path[1:]):
            adj[a].add(b)
            adj[b].add(a)
    return adj, boundary, actions


def decide(adj, boundary, actions):
    # 変数・節の区別を使わずに手から分割を復元する。
    y = [0] * len(adj)
    active = {p for p, _, _ in actions if p is not None}
    parts = [{v} for v in active]
    for p, out, m in actions:
        assert p not in out and len(set(out)) == len(out)
        if len(out) == 1:
            assert out[0] in boundary and (p in boundary or p in adj[out[0]])
        else:
            assert len(out) == 2 and out[1] in adj[out[0]]
            assert out[0] in boundary if p is None else p in adj[out[0]]
        if p is not None:
            y[p] -= m
        for v in out:
            y[v] += m
        touched = active.intersection({p, *out})
        merged = set().union(*(s for s in parts if s & touched))
        parts = [s for s in parts if s.isdisjoint(touched)]
        if merged:
            parts.append(merged)
    assert all(t >= 0 and (i in boundary or t <= 1) for i, t in enumerate(y))
    fixed = {v for v, t in enumerate(y) if t == 0}
    assert all(adj[v].isdisjoint(fixed) for v in fixed)

    options = []
    for part in parts:
        local = [(p, dest, m) for p, dest, m in actions if part.intersection(dest)]
        assert 1 <= len(part) <= 6 and part.isdisjoint(fixed)
        # 結合時には、異なる部分を結ぶ手がないことを上で確認した。
        for bits in product((0, 1), repeat=len(part)):
            if not any(bits):
                continue
            x = {v for v, selected in zip(part, bits) if selected}
            e = sum(m for p, dest, m in local if p not in x and x.intersection(dest))
            assert e == 1 if x == part else e >= 2
        choices = {v for v in part & boundary if adj[v].isdisjoint(fixed)}
        assert 1 <= len(choices) <= 3
        options.append(choices)

    def choose(i, used):
        if i == len(options):
            return True
        return any(choose(i+1, used | {v}) for v in options[i] if adj[v].isdisjoint(used))

    return choose(0, set())


def satisfiable(clauses):
    n = max(abs(v) for c in clauses for v in c)
    return any(all(any(assignment[abs(v)-1] == (v > 0) for v in clause)
                   for clause in clauses)
               for assignment in product((False, True), repeat=n))


def main():
    clauses = [c for k in (1, 2, 3)
               for c in combinations_with_replacement((-2, -1, 1, 2), k)]
    for length in (1, 2, 3):
        size = satisfiable_count = max_vertices = 0
        for formula in combinations_with_replacement(clauses, length):
            adj, boundary, actions = reduce_formula(formula)
            answer = decide(adj, boundary, actions)
            assert answer == satisfiable(formula), formula
            size += 1
            satisfiable_count += answer
            max_vertices = max(max_vertices, len(adj) + 1)
        print(length, size, satisfiable_count, max_vertices)


if __name__ == "__main__":
    main()
