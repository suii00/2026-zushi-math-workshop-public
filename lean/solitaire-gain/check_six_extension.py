"""SixExtension.md. All one-point extensions from six to seven holes."""
from functools import cache
from itertools import combinations, combinations_with_replacement
from sys import argv
from check_example import jumps, successors
from check_square_vertex import base6
from check_twin_series import BASE, TYPES


def covers(edges, bound):
    # Every cover of size <= bound contains a returned subset.
    if not edges:
        yield frozenset()
    elif bound:
        for v in min(edges):
            for t in covers({a for a in edges if v not in a}, bound-1):
                yield t | {v}


def can(edges, starts):
    paths = jumps(edges)

    @cache
    def one(s):
        return len(s) == 1 or any(map(one, successors(paths, s)))

    return any(one(frozenset(s)) for s in starts)


def negative():
    singles = rest = 0
    for g in base6():
        # A single neighbour here gives a cover containing the new point.
        starts = [{*range(6), j, 16} for j in (6, 7)]
        special = (8, 11, 13, 14)
        for u in set(range(15))-set(special):
            assert can(g | {(u, 16)}, starts)
            singles += 1
        for row in [(0,), (1,), (1, 4)]:
            e = g | {(u, 15) for u in row} | {(15, 16)}
            assert can(e, starts)
            singles += 1
        # No other neighbour is possible. Force the endpoints of all
        # permissible additional edges into the certificate of failure.
        force = {0, 1, 4} if (4, 14) in g else {0, 1}
        for k in range(1, 5):
            for row in combinations(special, k):
                e = g | {(u, 16) for u in row}
                assert can(e, [t for t in set(covers(e, 8)) if force <= t])
                rest += 1
    print("blocked", singles, rest)


def positive(a, b, t):
    g = base6()[0] | {(t, 15), (a, 16), (b, 16)}
    if t == 1:
        g.add((4, 15))
    assert can(g - {(6, 7)}, [{*range(6), 16}])
    starts = set(covers(g, 8))
    assert min(map(len, starts)) == 8

    # Add every optional edge. The special case t=1 keeps 14 a leaf.
    q = g | {(3, 13)}
    if t != 1:
        q.add((4, 14))
        q.add((t ^ 1, 15))
    groups = []
    for i, row in enumerate([(0,), (1, 4), (2, 3), (4, 5)]):
        group = range(17+7*i, 24+7*i)
        groups.append(group)
        q.update((v, j) for v in row for j in group)
    paths = jumps(q)

    def canonical(s):
        u = {v for v in s if v < 17}
        for group in groups:
            u.update(group[:len(s.intersection(group))])
        return frozenset(u)

    seen = set(starts)
    todo = list(seen)
    for s in todo:
        assert len(s) >= 2
        for state in successors(paths, s):
            u = canonical(state)
            if u not in seen:
                seen.add(u)
                todo.append(u)
    print("extends", a, b, t, len(starts), len(seen))
    return len(seen)


def samples(out):
    for n in range(15, 19):
        blocked = 0
        for row in combinations_with_replacement(TYPES, n-12):
            if not all(any(t >> i & 1 for t in row) for i in (0, 2, 5)):
                continue
            g = BASE | {(i, b) for b, t in enumerate(row, 12)
                        for i in range(6) if t >> i & 1}
            a = sum(t in (4, 8, 12) for t in row)
            b = sum(t in (16, 32, 48) for t in row)
            ok = a >= 2 or b >= 2 or (32 in row and 18 in row)
            blocked += not ok
            print(n, int(ok), len(g), *(x for e in sorted(g) for x in e), file=out)
        assert blocked == (n-14)*(n-11)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    negative()
    triples = [(8,15,2), (8,15,3), (11,15,4), (11,15,5), (11,14,1)]
    assert [positive(*p) for p in triples] == [723, 723, 624, 624, 2972]
    if len(argv) > 1:
        with open(argv[1], "w", encoding="utf-8") as out:
            samples(out)
