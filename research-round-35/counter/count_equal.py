"""Equal.md. Count ordered productions with bivariate generating functions."""

import sys
from collections import Counter


# Variables are (number of vertices, number of unmatched white vertices).
def mul(a, b):
    product = Counter()
    for (n, u), x in a.items():
        for (m, v), y in b.items():
            if n+m <= 24 and u+v <= 4:
                product[n+m, u+v] += x*y
    return product


def seq(a):
    assert all(n > 0 for n, u in a)
    power = total = Counter({(0, 0): 1})
    while power:
        power = mul(power, a)
        total += power
    return total


def count():
    one = Counter({(1, 0): 1})
    base = Counter({(1, 1): 1, (4, 0): 1})
    a = b = z = f = Counter()
    for _ in range(26):
        white = seq(z)
        black = seq(b+f)
        full = seq(a+b+f)
        i = mul(one, white)
        v = mul(mul(i, z), white)
        x = mul(one, seq(b))
        j = mul(one, black)
        y = mul(mul(j, a), full)
        h = mul(one, j)
        k = mul(mul(one, v)+mul(z, b+f), black)
        next_a = mul(base+mul(one, x+y)+mul(h, k), white)
        next_b = mul(mul(one, v)+mul(z, a+b+f), full)
        next_z = mul(mul(one, i), full)
        next_f = mul(mul(one, i), seq(b))
        if (a, b, z, f) == (next_a, next_b, next_z, next_f):
            return a+b+f
        a, b, z, f = next_a, next_b, next_z, next_f
    raise AssertionError("series did not stabilize")


def main():
    if not __debug__:
        raise RuntimeError("assertions are required")
    settings, *lines, end = sys.stdin.read().splitlines()
    head, generated, opened, history = settings.split()
    assert head == "productions" and opened == "opened"
    assert int(generated) > 0 and int(history) > 0 and end == "verified"
    ways = count()
    totals = [0]*9
    for unmatched, row in zip((0, 2, 4), lines, strict=True):
        u, *data, depth = map(int, row.split())
        roots, size, low, raw, distinct, calls, a, b, visits = data
        assert u == unmatched and ways[24, u] == size
        assert 0 <= low <= roots <= size and 0 <= distinct <= raw <= size
        assert distinct <= calls <= visits and 0 <= depth <= 253
        assert a+b <= calls-distinct
        totals = [x+y for x, y in zip(totals, data, strict=True)]
        print(u, size)
    print("total", *totals)


if __name__ == "__main__":
    main()
