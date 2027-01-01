"""Cycles.md. Check the three ordered-expression counts by formal series."""

from collections import Counter
import sys

ORDER = 27 if sys.argv[1:] == ["27"] else 24
TREES = 4 if ORDER == 27 else 3


# Exponents count vertices, closed white trees, and closed odd cycles.
def mul(a, b):
    result = Counter()
    for (i, u, r), x in a.items():
        for (j, v, s), y in b.items():
            if i+j <= ORDER and u+v <= TREES and r+s <= 2 and u+v+r+s <= TREES+1:
                result[i+j, u+v, r+s] += x*y
    return result


def seq(a):
    assert all(i > 0 for i, u, r in a)
    power = total = Counter({(0, 0, 0): 1})
    while power:
        power = mul(power, a)
        total += power
    return total


def count():
    point = Counter({(1, 0, 0): 1})
    square = Counter({(4, 0, 0): 1})
    tree = Counter({(0, 1, 0): 1})
    cycle = Counter({(0, 0, 1): 1})
    prev = (Counter(),)*9
    for _ in range(ORDER+4):
        a, b, z, f, e, m, n, c, r = prev
        heart = mul(cycle, e+n)
        white_cycle = mul(cycle, m)
        black_child = heart+mul(tree, r)
        white = seq(z+black_child)
        black = seq(b+f+black_child)
        full = seq(a+b+f+black_child+white_cycle)
        no_flex = seq(b+black_child)
        i = mul(point, white)
        v = mul(mul(i, z+black_child), white)
        x = mul(point, no_flex)
        j = mul(point, black)
        y = mul(mul(j, a+white_cycle), full)
        h = mul(point, j)
        k = mul(mul(point, v)+mul(z, b+f+black_child), black)
        next_a = mul(square+mul(point, x+y)+mul(h, k), white)
        next_b = mul(mul(point, v)+mul(z, a+white_cycle), full)
        next_z = mul(mul(point, i), full)
        next_f = mul(mul(point, i), no_flex)
        d = mul(point, full)
        ell = mul(i, d+e)
        next_e = mul(d, ell)
        next_m = mul(ell, d+e)
        next_n = mul(e, ell)
        roots = a+b+f+heart+white_cycle+mul(tree, c+r)
        g = mul(point, seq(roots))
        o = mul(g, c)
        next_c = mul(point, seq(o+mul(tree, r)))
        next_r = mul(o, c)
        new = (next_a, next_b, next_z, next_f, next_e, next_m, next_n, next_c, next_r)
        if new == prev:
            return roots
        prev = new
    raise AssertionError("series did not stabilize")


def main():
    if not __debug__:
        raise RuntimeError("assertions are required")
    if sys.argv[1:] not in ([], ["27"]):
        raise SystemExit("expected no argument or 27")
    settings, *lines, end = sys.stdin.read().splitlines()
    assert settings.split()[::2] == ["generated", "opened", "detail"]
    assert all(int(x) > 0 for x in settings.split()[1::2])
    assert end == "verified"
    table = count()
    sums = [0]*11
    cases = ((2, 1), (4, 1), (3, 2)) if ORDER == 27 else ((1, 1), (3, 1), (2, 2))
    for expect, line in zip(cases, lines, strict=True):
        u, r, *data, depth = map(int, line.split())
        roots, size, low, tried, weak, raw, distinct, calls, protected, whole, visits = data
        assert (u, r) == expect and table[ORDER, u, r] == size
        assert 0 <= low <= roots <= size and 0 <= weak <= tried <= size
        assert 0 <= distinct <= raw <= size and distinct <= calls <= visits
        assert 0 <= protected+whole <= calls-distinct and 0 <= depth <= (ORDER-1)*(ORDER-2)//2
        sums = [x+y for x, y in zip(sums, data, strict=True)]
        print(u, r, size)
    print("total", *sums)


if __name__ == "__main__":
    main()
