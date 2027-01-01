"""LowMatching.md. Count ordered expressions by formal power series."""

import sys
from collections import Counter


# Exponents of points, outside pairs and closed trees.
def mul(a, b):
    out = Counter()
    for (n, p, r), v in a.items():
        for (m, q, s), w in b.items():
            if n+m <= 22 and p+q <= 8 and r+s <= 2:
                out[n+m, p+q, r+s] += v*w
    return out


def stars(children):
    # One vertex with a list of children, z/(1-children).
    a = result = Counter({(1, 0, 0): 1})
    while a:
        a = mul(a, children)
        result += a
    return result


def ways():
    pair = Counter({(0, 1, 0): 1})
    close = Counter({(0, 0, 1): 1})
    s = h = y = z = Counter()
    for _ in range(24):
        both = s + s
        f = mul(close, h + z)
        new_s = mul(pair, mul(stars(both + f), stars(s)))
        # H is a J with at least one Y child. X cannot have a Z child.
        jh = stars(s + f + y)
        new_h = jh - stars(s + f)
        new_y = mul(stars(s + mul(close, h)), jh)
        new_z = mul(y, jh)
        updated = new_s, new_h, new_y, new_z
        if updated == (s, h, y, z):
            return both + f
        s, h, y, z = updated
    raise AssertionError("the series did not stabilize")


def main():
    if not __debug__:
        raise RuntimeError("assertions are required")
    data = iter(sys.stdin)
    header, count = next(data).split()
    assert header == "rest" and int(count) > 0
    for _ in range(9):
        p, r, need, least, *by_type = map(int, next(data).split())
        assert p > 0 and r > 0 and least >= need
        assert len(by_type) == 3 and min(by_type) > 0

    num = ways()
    for n, r, need, lo, hi in ((15, 1, 4, 2, 6), (19, 1, 5, 2, 8),
                               (20, 2, 5, 2, 7), (22, 2, 5, 3, 8)):
        label, *row = next(data).split()
        assert label == "forest" and list(map(int, row[:3])) == [n, r, need]
        totals = Counter()
        for p in range(lo, hi+1):
            k, roots, expressions, low, replay, checks, visits = map(int, next(data).split())
            assert k == p and num[n, p, r] == expressions
            assert 0 <= low <= roots <= expressions and roots > 0
            assert 0 <= replay <= checks <= visits
            totals.update(expressions=expressions, low=low, replay=replay,
                          checks=checks, visits=visits)
        print(n, *(totals[key] for key in ("expressions", "low", "replay", "checks", "visits")))
    assert next(data).strip() == "verified" and not list(data)


if __name__ == "__main__":
    main()
