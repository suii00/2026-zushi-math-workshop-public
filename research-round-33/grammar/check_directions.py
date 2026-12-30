"""Directions.md. SCC profiles and direct checks for divisibility chains."""

from itertools import permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "research-round-32/counts"))
from dyadic import Doubles, Layer


def split(nodes, edges):
    """Kosaraju, iterative in the number of vertices."""
    adj = {i: [] for i in nodes}
    rev = {i: [] for i in nodes}
    for a, b, _ in edges:
        adj[a].append(b)
        rev[b].append(a)
    seen, order = set(), []
    for z in nodes:
        if z in seen:
            continue
        stack = [(z, False)]
        while stack:
            i, after = stack.pop()
            if after:
                order.append(i)
            elif i not in seen:
                seen.add(i)
                stack.append((i, True))
                stack.extend((j, False) for j in adj[i] if j not in seen)
    assert len(order) == len(nodes)
    owner, parts = {}, []
    for z in reversed(order):
        if z in owner:
            continue
        j = len(parts)
        group = [z]
        owner[z] = j
        for v in group:
            for w in rev[v]:
                if w not in owner:
                    owner[w] = j
                    group.append(w)
        parts.append((group, []))
    lists = [set(), set()]  # incoming and outgoing
    for a, b, d in edges:
        i, j = owner[a], owner[b]
        if i == j:
            parts[i][1].append((a, b, d))
        else:
            assert i < j
            lists[0].add(j)
            lists[1].add(i)
    return [(v, e, int(i in lists[0]), int(i in lists[1]))
            for i, (v, e) in enumerate(parts)]


def profile(n, edges):
    levels = sorted({d for _, _, d in edges})
    assert all(0 <= u < n and 0 <= v < n and u != v and d > 0
               for u, v, d in edges)
    assert all(y % x == 0 for x, y in zip(levels, levels[1:]))
    todo = [(v, e, 1, 1, 0) for v, e, _, _ in split(range(n), edges)]
    k, p = 0, 1
    while todo:
        v, e, a, b, depth = todo.pop()
        k, p = max(k, depth), max(p, a, b)
        if not e:
            continue
        high = max(d for _, _, d in e)
        rest = [t for t in e if t[2] < high]
        for w, f, inc, out in split(v, rest):
            todo.append((w, f, a + inc*b, b + out*a, depth + (inc | out)))
    assert p <= 1 << k
    return len(levels), k, p


def distributions(total, n):
    if n == 1:
        yield (total,)
        return
    for a in range(total+1):
        for y in distributions(total-a, n-1):
            yield (a, *y)


def closure(states, edges):
    index = {s: i for i, s in enumerate(states)}
    rows = []
    for i, s in enumerate(states):
        row = 1 << i
        for a, b, d in edges:
            if s[a] >= d:
                t = list(s)
                t[a] -= d
                t[b] += d
                row |= 1 << index[tuple(t)]
        rows.append(row)
    for i, path in enumerate(rows):
        for j, row in enumerate(rows):
            if row & (1 << i):
                rows[j] |= path
    return rows


def labels(n, edges):
    """Cut residues via all weak components below each threshold."""
    tests = []
    for d in sorted({q for _, _, q in edges}):
        low = [(a, b, q) for a, b, q in edges if q < d]
        low += [(b, a, q) for a, b, q in low]
        tests.extend((v, d) for v, *_ in split(range(n), low))
    return lambda s: tuple(sum(s[i] for i in v) % d for v, d in tests)


def test_strong(n, edges, total):
    assert len(split(range(n), edges)) == 1
    level, k, p = profile(n, edges)
    high = max(d for _, _, d in edges)
    low = [e for e in edges if e[2] < high]
    label = labels(n, edges)
    checks = 0
    for size in range(total+1):
        states = list(distributions(size, n))
        all_rows = closure(states, edges)
        before = closure(states, low)
        groups = {}
        for i, s in enumerate(states):
            groups[label(s)] = groups.get(label(s), 0) | (1 << i)
        supplies = sum(1 << i for i, s in enumerate(states) if max(s) >= high)
        back = 0
        for i, row in enumerate(before):
            if supplies >> i & 1:
                back |= row
        for i, s in enumerate(states):
            group = groups[label(s)]
            expected = before[i]
            if before[i] & supplies:
                expected |= group & back
            assert all_rows[i] == expected
            if k == 0:
                assert all_rows[i] == group
            # For each higher amount, only one forward activation is needed.
            for q in range(high, size+1):
                large = sum(1 << j for j, t in enumerate(states) if max(t) >= q)
                assert bool(all_rows[i] & large) == bool(before[i] & supplies and group & large)
            checks += len(states)
    return (level, k, p), checks


def nested(code):
    edges = []
    for i, step in enumerate(code, 1):
        # Add i to the previous component, using zero or one small arc.
        d = 1 << i
        edges.extend([(0, i, d), (i, 0, d)])
        if step == "o":
            edges.append((0, i, 1))
        elif step == "i":
            edges.append((i, 0, 1))
        elif step != ".":
            raise ValueError(step)
    return len(code)+1, edges


def main():
    pairs = list(permutations(range(3), 2))
    stats = {}
    for ds in product((0, 1, 2, 4), repeat=len(pairs)):
        edges = [(a, b, d) for (a, b), d in zip(pairs, ds) if d]
        if len(split(range(3), edges)) == 1:
            (h, k, p), count = test_strong(3, edges, 6)
            row = stats.setdefault(k, [0, 0, 0])
            row[0] += 1
            row[1] += count
            row[2] = max(row[2], p)
    for k, row in sorted(stats.items()):
        print("three", k, *row)
    for code in ("...", "ooo", "oio", "ioi"):
        shape, count = test_strong(*nested(code), 9)
        print("direct", code, *shape, count)
    for name, code in (("closed", "."*60), ("out", "o"*60),
                       ("alternate", "oi"*30), ("runs", "o"*30 + "i"*30)):
        print("chain", name, *profile(*nested(code)))
    for n in range(2, 6):
        g = Layer("A"*n, [(j, -j) for j in range(1, n+1)])
        h, k, p = profile(len(g.owner), g.edges)
        assert (k, p) == (n+1, 1 << (n+1))
        print("layer", n, len(g.owner), len(g.edges), h, k, p)
        if n == 2:
            graph = Doubles(g)
            w = graph.weights
            edges = [(a, b, max(w[a], w[b])) for a, b in graph.links()]
            h, j, r = profile(len(w), edges)
            assert (j, r) == (k, p)
            print("dyadic", n, len(w), len(edges), h, j, r)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    main()
