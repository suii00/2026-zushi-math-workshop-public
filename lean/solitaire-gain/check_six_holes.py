"""Independent counts, permitted edges, and a finite upper bound for SixHoles.md."""
from functools import cache
from itertools import combinations
from math import factorial
from check_example import jumps, successors


def ends(k):
    # Fully labelled starting pegs. New holes first used in increasing order.
    @cache
    def count(s, t, z):
        if s+t == 2:
            return int(s > 0)
        ans = 0
        for i, j, pairs in [(1, 1, s*(s-1)), (1, 0, s*t), (0, 1, s*t)]:
            if not pairs:
                continue
            a, b = s-i-j, t-2+i+j
            if s < k:
                ans += pairs*(k-s)*count(a+1, b, z)
            if j:  # middle peg is on a vertex of the starting set
                ans += pairs*((z-t)*count(a, b+1, z)+count(a, b+1, z+1))
        return ans

    total = count(k, 0, 2)
    assert total % factorial(k-2) == 0
    return total // factorial(k-2)


BASE = {(0, 6), (0, 1), (1, 7), (6, 7), (0, 2), (2, 8), (3, 8), (3, 9),
        (1, 9), (1, 10), (4, 10), (4, 11), (5, 11)}
S = frozenset(range(6))


def blocked(edges):
    paths = jumps(edges)

    @cache
    def solve(p):
        return len(p) == 1 or any(map(solve, successors(paths, p)))

    return not solve(S | {6}) and not solve(S | {7})


def necessities():
    assert blocked(BASE)
    choices = {e for e in combinations(range(12), 2) if e[0] in S}-BASE
    assert all(not blocked(BASE | {e}) for e in choices)
    pairs = [e for e in combinations(sorted(S), 2) if blocked(BASE | {(v, 12) for v in e})]
    assert pairs == [(1, 4), (2, 3), (4, 5)]
    print("old edges excluded", len(choices), "possible pairs", pairs)
    paths = jumps(BASE)
    for miss, extra, seq in [
        (0, {6, 7}, [(7,6,0), (0,2,8), (8,3,9), (9,1,10), (10,4,11), (5,11,4)]),
        (2, {6, 8}, [(0,1,7), (8,3,9), (6,7,1), (9,1,10), (10,4,11), (5,11,4)]),
        (5, {6,11}, [(0,1,7), (11,4,10), (7,6,0), (2,0,1), (10,1,9), (9,3,8)]),
    ]:
        s = (S-{miss}) | extra
        assert all(s.intersection(e) for e in BASE)
        for a,b,c in seq:
            assert (a,b,c) in paths and {a,b} <= s and c not in s
            s = (s-{a,b}) | {c}
        assert len(s) == 1


def unlimited():
    least = BASE | {(0, 12), (2, 13), (5, 14)}
    starts = [s for h in range(8) for s in map(frozenset, combinations(range(15), h))
              if all(s.intersection(e) for e in least)]
    assert starts == [S | {6}, S | {7}, (S-{0}) | {6, 12}]
    large = least | {(3, 13), (4, 14)}
    groups = []
    for i, nb in enumerate([(0,), (1,4), (2,3), (4,5)]):
        group = range(15+6*i, 21+6*i)
        groups.append(group)
        large.update((a, b) for a in nb for b in group)
    paths = jumps(large)

    def canonical(s):
        p = {v for v in s if v < 15}
        for g in groups:
            p.update(g[:len(s.intersection(g))])
        return frozenset(p)

    seen = set(starts)
    for s in starts:
        assert len(s) >= 2
        for t in successors(paths, s):
            u = canonical(t)
            if u not in seen:
                seen.add(u)
                starts.append(u)
    counts = [sum(len(a) == h for a in seen) for h in range(2, 8)]
    assert counts == [44, 104, 135, 81, 29, 3]
    print("symbolic states", len(seen), counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    totals = [ends(i) for i in range(2, 7)]
    assert totals == [1, 18, 300, 10460, 475290]
    print("counts", totals)
    necessities()
    unlimited()
