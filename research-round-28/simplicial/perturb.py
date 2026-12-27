"""Single-bit tests for non-expansive maps. Python 3.12, no packages."""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from pathlib import Path
import runpy


def basis(n):
    return [1 << i for i in range(n)]


def neighbors(x, n):
    return [x] + [x ^ e for e in basis(n)]


def maps(n):
    """Images of cube edges have length at most one."""
    f = []
    ball = [set(neighbors(x, n)) for x in range(1 << n)]

    def visit(x):
        if x == len(ball):
            yield tuple(f)
            return
        choices = set(range(len(ball)))
        for e in basis(n):
            if x & e:
                choices &= ball[f[x ^ e]]
        for y in choices:
            f.append(y)
            yield from visit(x+1)
            f.pop()

    yield from visit(0)


def test_period(f, x):
    """Initial distance one. Return the period at x, or zero if transient."""
    y = f(x)
    first = y ^ x
    assert first.bit_count() == 1
    s, bit = 0, first
    while bit and not (s & bit):
        assert bit.bit_count() == 1
        s |= bit
        bit = f(x ^ bit) ^ y
    if bit == first and f(x ^ s) == y ^ s:
        return 2*s.bit_count()
    return 0


def direct(f, x):
    y = x
    seen = set()
    while y not in seen:
        seen.add(y)
        y = f(y)
    return len(seen) if y == x else 0


def cubes():
    for n in (1, 2, 3):
        count = 0
        by_period = Counter()
        for f in maps(n):
            count += 1
            for x, y in enumerate(f):
                if (x ^ y).bit_count() == 1:
                    p = test_period(f.__getitem__, x)
                    assert p == direct(f.__getitem__, x)
                    by_period[p] += 1
        print("cube", n, "maps", count, "periods", dict(sorted(by_period.items())))
    assert not test_period((1, 3, 0, 1).__getitem__, 0)


def play(x, choices):
    if not x & 1:
        free = choices & ~x
        x |= free & -free
    return x >> 1


def forecast(x, rows):
    for choices in rows:
        x = play(x, choices)
    return x


def merge_time(x, n, rows, r=1):
    images = {x ^ sum(z) for i in range(r+1) for z in combinations(basis(n), i)}
    for t, choices in enumerate(rows, start=1):
        images = {play(z, choices) for z in images}
        x = play(x, choices)
        if sum((z ^ x).bit_count() == r for z in images) <= 1:
            return t
    return None


def six():
    path = Path(__file__).resolve().parents[2] / "research-round-27/simplicial/frontier.py"
    lib = runpy.run_path(str(path))
    tables = {}
    tested = []
    for b in range(29):
        for m in range(8):
            with redirect_stdout(StringIO()):
                tables[m, b] = lib["solve"](m, b, tables)
        allowed, start, period = lib["permission"](7, b, tables)
        row = tables[7, b]
        if row.period <= period:
            continue
        # Locate the symmetric greedy matching in the verified periodic tail.
        h = max(start, row.start+b)
        def mask(i):
            return sum(1 << d for d in range(b+1) if allowed(i, i+d))

        x = forecast(0, map(mask, range(h)))
        cycle = list(map(mask, range(h, h+period)))

        def f(z):
            return forecast(z, cycle)

        y = f(x)
        r = (x ^ y).bit_count()
        assert r in (1, 2)
        p = direct(f, x)
        assert p == 2
        if r == 1:
            assert test_period(f, x) == p
        t = merge_time(y, b, cycle * (b+1), r)
        assert t is not None
        print("height", b, "distance", r, "cut", h, "input", period, "output", p*period, "merge", t)
        tested.append(b)
    assert tested == [3, 5, 8, 12, 22, 28]
    # The greedy graph having only one allowed distance need not merge.
    for b in range(1, 33):
        f = lambda x: play(x, 1 << b)
        assert test_period(f, 0) == direct(f, 0) == 2*b


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    cubes()
    six()
