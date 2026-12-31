"""Two adjacent matching edges can contribute in both trials. Python 3.12."""

from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from check_odd_path import (INTERNAL, LEFT, RIGHT, children, choices, closure,
                            decode, multiply, retain)


def union(*matrices):
    return tuple(merge(row) for row in zip(*matrices, strict=True))


def merge(row):
    result = 0
    for mask in row:
        result |= mask
    return result


def subset(a, b):
    return all(x & y == x for x, y in zip(a, b, strict=True))


def flags(i, k, m, j, x, y):
    first = choices(i, m)
    second = choices(j, k)
    result = 0
    for a, b in decode(x):
        for c, d in decode(y):
            p, q = first[a][c], second[d][b]
            if p < 0 or q < 0:
                continue
            if p and q:
                return 15
            result |= 1 | (2 if p else 0) | (4 if q else 0)
    return result


def profiles(groups, left, right):
    def one(x, y):
        rows = [[flags(i, k, m, j, x, y) for m, j in right] for i, k in left]
        return tuple(tuple(sum(1 << h for h, f in enumerate(row) if f & bit)
                           for row in rows) for bit in (1, 2, 4, 8))

    all_rows = {one(x, y) for x, y in product(groups, repeat=2)}
    # All four matrices must be compared together.
    kept = []
    for row in sorted(all_rows, key=lambda r: sum(t.bit_count() for m in r for t in m)):
        if not any(all(subset(a, b) for a, b in zip(old, row, strict=True))
                   for old in kept):
            kept.append(row)
    return kept


def check(left, right):
    def ordinary(family):
        return retain(union(a[1], a[2]) for a in family)

    def both(a, b):
        # Assign each trial's required peg to one of the two edges.
        return union(*(multiply(a[i], b[3 - i]) for i in range(4)))

    old = retain(multiply(a, b) for a, b in product(ordinary(left), ordinary(right)))
    new = retain(both(a, b) for a, b in product(left, right))
    assert all(any(subset(x, y) for x in old) for y in new)
    print("profiles, ordinary products, both", len(left), len(right), len(old), len(new))


def verify(groups):
    assert len(groups) == 48
    mid = profiles(groups, INTERNAL, INTERNAL)
    left = profiles(groups, LEFT, INTERNAL)
    right = profiles(groups, INTERNAL, RIGHT)
    check(left, mid)
    check(mid, mid)
    check(mid, right)


def main():
    assert __debug__
    with TemporaryDirectory() as directory:
        base = children(Path(directory))
    verify(closure(base))


if __name__ == "__main__":
    main()
