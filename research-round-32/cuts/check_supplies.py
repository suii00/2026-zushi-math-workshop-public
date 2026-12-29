"""Small exact checks for Supplies.md. Use all subsets for the minimizations."""
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, prod


def subsets(x):
    y = x
    while y:
        yield y
        y = (y - 1) & x


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


def count(e, k, w):
    full = len(e) - 1

    def visit(domain, chosen, free, lower):
        if not domain:
            return 1
        f = {x: e[x] + (x & chosen).bit_count() for x in subsets(domain)}
        m = min(f.values())
        assert m > lower
        if m >= k:
            return prod(sum(w[i]) for i in bits(free))
        todo = domain
        total = 1
        for y in reversed(list(subsets(domain))):
            if f[y] != m or y & ~todo:
                continue
            todo ^= y
            before = 1
            group = 0
            remain = y & free
            for p in bits(remain):
                remain ^= p
                group += before * w[p][1] * visit(y, chosen | p, remain, m)
                before *= w[p][0]
            total *= group
        return total * visit(todo, chosen, free & todo, m)

    return visit(full, 0, full, -1)


def extreme(e):
    # This small test enumerates the extreme sets by definition.
    return {u for u in range(1, len(e))
            if all(e[x] > e[u] for x in subsets(u) if x != u)}


def tree_count(e, k, w, family):
    parts = {}
    for x in sorted(family):
        children = [y for y in parts if y & x]
        if not children:
            p = list(w[x])
        else:
            assert sum(children) == x
            p = [1]
            for y in children:
                a = parts.pop(y)
                b = [0] * (len(p) + len(a) - 1)
                for i, r in enumerate(p):
                    for j, t in enumerate(a):
                        b[i+j] += r * t
                p = b
        parts[x] = [v if e[x] + i >= k else 0 for i, v in enumerate(p)]
    return prod(sum(p) for p in parts.values())


def brute(e, k, w, family):
    full = len(e) - 1
    cuts = [(x, k - e[x]) for x in family if e[x] < k]
    return sum(prod(w[i][int(bool(i & s))] for i in bits(full))
               for s in range(full + 1)
               if all((s & x).bit_count() >= d for x, d in cuts))


def graphs(n, symmetric):
    arcs = list((combinations if symmetric else permutations)(range(n), 2))
    full = (1 << n) - 1
    w = {1 << i: (i + 1, n - i) for i in range(n)}
    tested = 0
    for mask in range(1 << len(arcs)):
        selected = [(1 << u, 1 << v) for j, (u, v) in enumerate(arcs)
                    if mask >> j & 1]
        if symmetric:
            selected += [(y, x) for x, y in selected]
        e = [sum(1 for x, y in selected if not s & x and s & y)
             for s in range(full + 1)]
        if symmetric:
            family = extreme(e)
        for k in range(n + 1):
            expected = brute(e, k, w, subsets(full))
            assert count(e, k, w) == expected
            if symmetric:
                assert tree_count(e, k, w, family) == expected
            tested += 1
    return tested


def ranks():
    tested = 0
    for n in range(2, 8):
        full = (1 << n) - 1
        w = {i: (1, 1) for i in bits(full)}
        for d in range(1, n):
            e = [0] + [min(d, n-x.bit_count()) for x in range(1, full + 1)]
            m = sum(comb(n, j) for j in range(d, n + 1))
            assert count(e, d, w) == m
            for x in subsets(full):
                if n - x.bit_count() == d:
                    e[x] -= 1
                    assert count(e, d, w) == m - 1
                    e[x] += 1
                    tested += 1
    return tested


def survey(k, rows, n):
    # rows lists the nonempty neighborhoods of right vertices, as left masks.
    a = k + len(rows)
    total = n + a
    graph = {(a + u, a + (u + i) % n)
             for u in range(n) for i in range(1, n // 2 + 1)}
    graph |= {(u, a) for u in range(k)}
    graph |= {(k + r, i) for r, nb in enumerate(rows)
              for i in range(k) if nb >> i & 1}
    graph |= {(a + i, u) for u in range(a) for i in range(1, k + 1)}
    assert not any((v, u) in graph for u, v in graph)
    for v in range(total):
        seen = {v}
        for _ in range(total):
            seen |= {y for x, y in graph if x in seen}
        assert len(seen) == total
    # Up to 15 vertices, check all cuts. Compare the least number of selected core vertices
    # required for each subset outside the core against a matching search.
    full = (1 << total) - 1
    core = full ^ ((1 << a) - 1)
    relevant = {}
    # For larger instances use the regular tournament cut bound.
    if total > 15:
        assert all(j * (n-j) // 2 >= k for j in range(1, n))
    domain = subsets(full) if total <= 15 else (core | y for y in range(1 << a))
    for x in domain:
        short = k - sum(1 for u, v in graph if x >> v & 1 and not x >> u & 1)
        if short > 0:
            assert x & core == core
            relevant[x ^ core] = short
    answer = 0
    for s in range(1 << a):
        d = max(0, max(v - (s & y).bit_count() for y, v in relevant.items()))
        missing = ((1 << k) - 1) & ~s
        possible = {missing}
        for r, nb in enumerate(rows):
            if s >> (k + r) & 1:
                possible |= {q ^ bit for q in possible for bit in bits(q & nb)}
        assert d == min(q.bit_count() for q in possible)
        answer += sum(comb(n, j) for j in range(d, n + 1))
    return answer


def interpolate(xs, ys, p):
    return sum(y * prod(Fraction(p - b, a - b) for b in xs if b != a)
               for a, y in zip(xs, ys, strict=True))


def reduction():
    tested = 0
    # Include the two interpolations in full even if the small instance
    # happens to have a lower degree than the proved bound.
    for k, rows, expected in [(1, [1], 2), (2, [3], 3), (2, [1], 2),
                              (1, [1, 1], 2)]:
        hs = list(range(len(rows) + 1))
        choices = []
        for h in hs:
            bigger = [v | (((1 << h) - 1) << (k + h*j)) for j, v in enumerate(rows)]
            size = k + len(rows) * h
            m = 1 << (size + len(rows))
            ns = list(range(2*size + 1, 4*size, 2))
            totals = [survey(size, bigger, n) - (m << n) for n in ns]
            choices.append(m + interpolate(ns, totals, 0))
            tested += len(ns)
        assert interpolate(hs, choices, -1) == expected
    return tested


if __name__ == "__main__":
    print("directed", sum(graphs(n, False) for n in range(1, 5)))
    print("undirected", sum(graphs(n, True) for n in range(1, 6)))
    print("oracle", ranks())
    print("oriented", reduction())
