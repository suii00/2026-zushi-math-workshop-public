"""Lift.md. Enumerate local words, their exact endpoints, and complete bipartite moves."""
from functools import cache
from itertools import product
from math import comb


def bits(s):
    while s:
        a = s & -s
        yield a
        s -= a


def possible(n, start, end, d, i, s):
    # The caller checks all intermediate sizes and the final size.
    r = (end & ~start).bit_count()
    if d+i:
        return r <= i+s
    if n == 2:
        return r == s % 2
    return r <= s and (r > 0 or s != 1)


def local(n, depth):
    full = (1 << n)-1
    by_size = [set() for _ in range(n+1)]
    for x in range(full+1):
        by_size[x.bit_count()].add(x)

    def test(start, states, k, d, i, s):
        assert states == {y for y in by_size[k] if possible(n, start, y, d, i, s)}
        total = 1
        if d+i+s == depth:
            return total
        if k:
            out = {x-a for x in states for a in bits(x)}
            total += test(start, out, k-1, d+1, i, s)
        if k < n:
            out = {x+b for x in states for b in bits(full-x)}
            total += test(start, out, k+1, d, i+1, s)
        if 0 < k < n:
            out = {x-a+b for x in states for a in bits(x) for b in bits(full-x)}
            total += test(start, out, k, d, i, s+1)
        return total

    # All initial sets of each size are equivalent by a permutation.
    return sum(test((1 << k)-1, {(1 << k)-1}, k, 0, 0, 0) for k in range(n+1))


def count_sequences(n, m, a, b, c, d):
    x,y = a-c,b-d
    if min(x,y) < 0:
        return 0
    if not x+y:
        return 1
    if a*b == 0 or (a == n and b == m) or c+d == 0:
        return 0
    first = 0 if a == n else 1 if b == m else None
    last = 0 if c == 0 else 1 if d == 0 else None
    if x+y == 1:
        label = int(y > 0)
        return int(first in (None,label) and last in (None,label))
    x -= (first == 0)+(last == 0)
    y -= (first == 1)+(last == 1)
    return 0 if min(x,y) < 0 else comb(x+y,x)


def bipartite(n, m):
    left = (1 << n)-1
    right = ((1 << m)-1) << n
    moves = [(a+b,c) for u,v in ((left,right),(right,left))
             for a in bits(u) for b in bits(v) for c in bits(u-a)]

    @cache
    def visit(p):
        out = {p}
        for take, put in moves:
            if take & p == take and not put & p:
                out.update(visit(p-take+put))
        return out

    @cache
    def paths(a, b, c, d):
        if a < c or b < d:
            return 0
        if (a,b) == (c,d):
            return 1
        return ((paths(a-1,b,c,d) if a and 0 < b < m else 0)
                + (paths(a,b-1,c,d) if b and 0 < a < n else 0))

    @cache
    def schedules(a,b,c,d):
        count = count_sequences(n,m,a,b,c,d)
        assert count == paths(a,b,c,d)
        return count

    yes = 0
    for p in range(1 << (n+m)):
        a,b = (p & left).bit_count(), (p & right).bit_count()
        for q in range(1 << (n+m)):
            c,d = (q & left).bit_count(), (q & right).bit_count()
            ok = (schedules(a,b,c,d) > 0
                  and possible(n, p & left, q & left, a-c, 0, b-d)
                  and possible(m, p & right, q & right, b-d, 0, a-c))
            assert ok == (q in visit(p))
            yes += ok
    return 1 << (2*(n+m)), yes


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("words", *(local(n, 7) for n in range(1, 8)))
    rows = (bipartite(n,m) for n,m in product(range(1,10), repeat=2) if n+m <= 9)
    print("pairs", *map(sum,zip(*rows)))
