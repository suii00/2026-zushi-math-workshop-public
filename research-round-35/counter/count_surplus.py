"""Surplus.md. Count the marked groups, critical trees and matched pairs."""

from collections import Counter
import sys

ORDER = int(sys.argv[1]) if sys.argv[1:] in (["26"], ["27"]) else 24
TREES = 5 if ORDER == 27 else 4


# n vertices, u critical trees, k marked vertices.
# The parity of k is the exponent of the singleton variable, whose square is zero.
def mul(a, b):
    result = Counter()
    for (i, u, k), x in a.items():
        for (j, v, h), y in b.items():
            if i+j <= ORDER and u+v <= TREES and k+h <= 4 and k%2+h%2 <= 1:
                result[i+j, u+v, k+h] += x*y
    return result


def seq(a):
    assert all(i > 0 for i, u, k in a)
    power = total = Counter({(0, 0, 0): 1})
    while power:
        power = mul(power, a)
        total += power
    return total


def count():
    point = Counter({(1, 0, 0): 1})
    square = Counter({(4, 0, 0): 1})
    tree = Counter({(0, 1, 0): 1})
    single = Counter({(0, 0, 1): 1})
    pair = Counter({(0, 0, 2): 1})
    prev = (Counter(),)*8
    for _ in range(ORDER+4):
        a, b, z, f, d, e, c, r = prev
        p = mul(d, d)
        ell = mul(d, e)+mul(e, d)+mul(e, e)
        need = mul(single, d)+mul(pair, p)
        ready = mul(single, e)+mul(pair, ell)
        extra = ready+mul(tree, r)
        white = seq(z+extra+need)
        black = seq(b+f+extra)
        full = seq(a+b+f+extra)
        no_flex = seq(b+extra)
        i = mul(point, white)
        v = mul(mul(i, z+extra+need), white)
        x = mul(point, no_flex)
        j = mul(point, black)
        y = mul(mul(j, a), full)
        h = mul(point, j)
        k = mul(mul(point, v)+mul(z, b+f+extra), black)
        next_a = mul(square+mul(point, x+y)+mul(h, k), white)
        next_b = mul(mul(point, v)+mul(z, a), full)
        next_z = mul(mul(point, i), full)
        next_f = mul(mul(point, i), no_flex)
        next_d = j
        next_e = mul(mul(d, a), full)
        roots = a+b+f+ready+mul(tree, c+r)
        g = mul(point, seq(roots))
        o = mul(g, c)
        next_c = mul(point, seq(o+mul(tree, r)))
        next_r = mul(o, c)
        new = (next_a, next_b, next_z, next_f, next_d, next_e, next_c, next_r)
        if new == prev:
            return roots
        prev = new
    raise AssertionError("series did not stabilize")


def main():
    if not __debug__:
        raise RuntimeError("assertions are required")
    if sys.argv[1:] not in ([], ["26"], ["27"]):
        raise SystemExit("expected no argument, 26, or 27")
    table = count()
    lines = iter(sys.stdin.read().splitlines())
    sums = [0]*9
    if ORDER == 27:
        header = "singletons"
        batches = [(0, ((1, 0), (3, 0), (3, 2), (5, 2), (5, 4))),
                   (1, ((4, 3),))]
    elif ORDER == 26:
        header = "singleton-limit"
        batches = [(1, ((2, 0), (3, 1), (4, 2)))]
    else:
        header = "singletons"
        batches = [(0, ((2, 2), (4, 2), (4, 4))), (1, ((3, 3),))]
    for singletons, cases in batches:
        settings = next(lines).split()
        assert settings[::2] == [header, "generated", "opened"]
        assert int(settings[1]) == singletons and min(map(int, settings[3::2])) > 0
        for expect in cases:
            u, k, *data, depth = map(int, next(lines).split())
            roots, size, low, raw, distinct, calls, protected, whole, visits = data
            assert (u, k) == expect and table[ORDER, u, k] == size
            assert 0 <= low <= roots <= size and 0 <= distinct <= raw <= size
            assert distinct <= calls <= visits and 0 <= depth <= (ORDER-1)*(ORDER-2)//2
            assert 0 <= protected+whole <= calls-distinct
            sums = [x+y for x, y in zip(sums, data, strict=True)]
            print(u, k, size)
        assert next(lines) == "verified"
    assert not list(lines)
    print("total", *sums)


if __name__ == "__main__":
    main()
