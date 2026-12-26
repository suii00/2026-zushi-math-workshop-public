"""Local checks for ThirdShape.md. Run with Python 3.12 and assertions."""
from functools import cache
from itertools import combinations


def add(g, a, b):
    assert a != b
    g[a].add(b)
    g[b].add(a)


def core(r, length, extra):
    n0 = 2*r + 1
    q = n0 + length
    g = [set() for _ in range(q + extra)]
    for a in range(1, n0, 2):
        add(g, 0, a)
        add(g, a, a + 1)
    add(g, 0, n0)
    for a in range(n0, q - 1):
        add(g, a, a + 1)
    return g, q


def low(g, cutoff):
    return {v for v in range(len(g)) if len(g[v]) < cutoff}


def shape(g, vertices):
    """Recognize the two shapes from the low induced graph and its exits."""
    exits = [v for v in vertices if g[v] - vertices]
    if len(exits) != 1:
        return 0
    v = exits[0]
    if len(g[v] & vertices) != 1:
        return 0
    seen = set()
    while len(g[v] & vertices - seen) == 1:
        seen.add(v)
        (v,) = g[v] & vertices - seen
    branch = g[v] & vertices - seen
    if len(branch) not in (2, 3):
        return 0
    seen.add(v)
    for a in branch:
        if len(g[a] & vertices) != 2:
            return 0
        (leaf,) = g[a] & vertices - {v}
        if g[leaf] & vertices != {a}:
            return 0
        seen.update((a, leaf))
    return len(branch) if seen == vertices else 0


def cutoffs():
    cases = [0, 0, 0, 0]
    for r in (2, 3):
        for m in (6, 7, 8):
            for missing in range(4):
                base, q = core(r, 4, m)
                high = set(range(q, q + m))
                for a, b in combinations(sorted(high), 2):
                    if a == q and b <= q + missing:
                        continue
                    add(base, a, b)
                for c in range(1, 4):
                    for contacts in combinations(sorted(high), c):
                        g = [row.copy() for row in base]
                        for a in contacts:
                            add(g, q - 1, a)
                        w = low(g, 5)
                        if w != set(range(q)):
                            continue
                        assert shape(g, w) == r
                        A = set(contacts)
                        for d in range(6, m + 2):
                            new = low(g, d)
                            Y = new - w
                            if not Y:
                                cases[0] += 1
                                assert shape(g, new) == r
                            elif A == Y and c == 1:
                                cases[1] += 1
                                assert shape(g, new) == r
                            else:
                                cases[2 + int(len(Y) > 1)] += 1
                                assert any(A - {y} for y in Y)
                                assert shape(g, new) == 0
    assert all(cases)
    print("cutoffs (unchanged, extension, one, several)", *cases)


def can_finish(g, target):
    """Reverse all jumps; the terminal target here is unique."""
    full = (1 << len(g)) - 1
    adj = [sum(1 << w for w in neighbours) for neighbours in g]
    jumps = [(1 << c, (1 << a) + (1 << b))
             for c in range(len(g)) for b in g[c] for a in g[b] - {c}]

    @cache
    def reaches(p):
        if p.bit_count() == len(g) - 1:
            return True
        holes = full ^ p
        return any(reaches((p - land) | take)
                   for land, take in jumps if p & land and holes & take == take)

    start = sum(1 << v for v in target)
    assert all(not (adj[v] & start) for v in target)
    return reaches(start)


def additions():
    cases = 0
    for j, m, fib in ((6, 7, 8), (7, 8, 13)):
        length = j - 2
        c = min(m//2, fib - m)
        base, q = core(2, length, m+1)
        old = set(range(q, q+m))
        I = {q, q+1}
        for a, b in combinations(sorted(old), 2):
            if {a, b} != I:
                add(base, a, b)
        C = set(sorted(old - I)[:c-j%2])
        if j % 2:
            C.add(q)
        assert len(C) == c and len(C & I) == j%2
        for v in C:
            add(base, v, q - 1)
        y = q + m
        target = {0, 2, 4, y} | set(range(6, q, 2)) | I
        for choices in combinations(sorted(old - I), 4):
            g = [row.copy() for row in base]
            for v in choices:
                add(g, v, y)
            assert shape(g, low(g, 5)) == 0
            assert low(g, 5) & old == set()
            # Uniqueness at this size also excludes any larger independent set.
            found = {s for s in combinations(range(len(g)), len(target))
                     if all(b not in g[a] for a, b in combinations(s, 2))}
            assert found == {tuple(sorted(target))}
            assert not can_finish(g, target)
            add(g, 5, q+2)
            assert can_finish(g, target)
            cases += 1
    print("one-point additions and shortcuts", cases)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    cutoffs()
    additions()
