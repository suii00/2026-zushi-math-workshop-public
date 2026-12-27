"""Direct checks at an outside parent, and on complete boards."""

from functools import cache
from itertools import combinations

from check_rigid_path_small import bits, chain, clique, numbers, play


@cache
def closure(m, v, side, selected):
    # Parent e starts vacant and must return to a vacancy.
    # Permit exactly one U and one D there.
    g = chain(m, selected)
    full = sum(g)
    target = sum(1 << i for i in range(side, 2*m, 2))
    e = 1 << len(g)
    g[e] = 0
    clique(g, (1 << v, e))
    jumps = {(i+j, k) for j in g for i in bits(g[j]) for k in bits(g[j]-i)}

    @cache
    def matches(outside, holes):
        if not outside or not holes:
            return 0
        a = outside & -outside
        best = matches(outside-a, holes)
        for b in bits(g[a] & holes):
            best = max(best, 1+matches(outside-a, holes-b))
        return best

    @cache
    def value(s, changes):
        best = -1000
        if changes == 2:
            assert not s & e
            o = s & ~target
            best = (s & target).bit_count()-2*o.bit_count()
            best += 2*matches(o, target & ~s)
        for p, q in jumps:
            if s & (p | q) != p:
                continue
            k = changes+bool(e & (p | q))
            if k <= 2:
                best = max(best, value(s-p+q, k))
        return best

    return value(full, 0)


def inputs(m):
    cases = [0, 0]
    fails = [0, 0]
    low = [100, 100]
    for v in range(2*m):
        t = int(v not in (0, 2*m-1))
        for k in range(m+1):
            for x in combinations(range(0, 2*m, 2), k):
                for y in combinations(range(1, 2*m, 2), k):
                    s = max(closure(m, v, 0, x), closure(m, v, 1, y))
                    cases[t] += 1
                    fails[t] += 2*s < m
                    low[t] = min(low[t], s)
    return cases, fails, low


def board(cycle, a, b):
    # A common outside parent connects two paths/cycles of order 6.
    g = {1 << i: 0 for i in range(21)}
    for i in (1, 2, 3+a, 9+b):
        clique(g, (1, 1 << i))
    for first in (3, 9):
        for i in range(first, first+5):
            clique(g, (1 << i, 2 << i))
        if cycle:
            clique(g, (1 << first, 1 << (first+5)))
    for group in ((1, 15, 16), (3, 4, 17, 18), (13, 14, 19, 20)):
        clique(g, [1 << i for i in group])
    full = sum(g)
    assert numbers(g, full) == (8, 10)
    f = play(g, full)
    assert 4 <= f <= 8
    return f


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for size in range(2, 5):
        print("UD", size, *inputs(size))
    for data in [(False, 0, 5), (False, 1, 2), (True, 0, 3)]:
        print("board", *data, board(*data))
