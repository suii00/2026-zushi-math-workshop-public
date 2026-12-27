"""Ordinary endpoints, the restored neighbour, and the rank-three rows."""

from collections import Counter
import sys

from check_private_cut import f, scores, other
from check_root_bundles import read_rows


def bounds(v):
    base, one = scores(v)[:2]
    b = max(base, f(v, "U", False))
    a = max(one, b)
    p = max(f(v, "D", False), f(v, "DD", False))
    q = f(v, "DU", False)+5
    return b, a, max(a, p+5, q), max(a, p, q), max(b, p, q-5)


def check(rows):
    for t in (0, 1):
        part = [v for v in rows if v[0] == t and v[1] == -1000]
        print("bit", t, len(part), "min", *map(min, zip(*map(bounds, part))),
              "other", min(map(other, part)))
        weak = Counter()
        for v in part:
            b, a, lo, mid, hi = bounds(v)
            assert other(v) >= -2
            if not t:
                assert b >= -2 and a >= 0
                continue
            assert b >= -6 and a >= -4
            assert lo >= -1 and mid >= -3 and hi >= -4
            if lo < 0:
                assert b >= -5
                weak[b, a, lo] += 1
        if t:
            print("low", sorted(weak.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions")
    with open(sys.argv[1]) as source:
        rows = read_rows(source)
        assert len(rows) == 4412 and len(read_rows(source)) == 1230
        assert not source.read().strip()
        check(rows)
    with open(sys.argv[2]) as source:
        assert list(map(int, next(source).split())) == [3, 17, 40, -1000]
        for size in (487, 222, 8969, 11657):
            rows = read_rows(source)
            assert len(rows) == size
        assert not source.read().strip()
        check(rows)
