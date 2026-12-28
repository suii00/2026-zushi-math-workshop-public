"""Exact deterministic decision trees for the known two-dimensional face."""
from functools import cache
from itertools import product

from face_oracle import isometries, survival

# Integers use the lower two bits for the base face.
def restrictions():
    choices = [[s] + [s ^ (1 << j) for j in range(4)] for s in range(4)]
    edges = ((0, 1), (0, 2), (1, 3), (2, 3))
    return [row for row in product(*choices)
            if all((row[i] ^ row[j]).bit_count() <= 1 for i, j in edges)]


def enters(g, a, b):
    f = [g[y & 3] | (y & 12) for y in list(range(4)) + list(a) + list(b) + list(range(4))]
    for x in range(16):
        for j in range(4):
            assert (f[x] ^ f[x ^ (1 << j)]).bit_count() <= 1
    # Sixteen iterations suffice to reach the eventual cycle.
    image = set(range(16))
    for _ in range(16):
        image = {f[x] for x in image}
    actual = image == set(range(4))
    faces = [{s: z >> 2 for s, z in enumerate(row) if z >= 4} for row in (a, b)]
    assert actual == (survival(2, 2, g, faces) is not None)
    return actual


def groups(rows):
    # One integer mask per possible answer. One partition per question.
    tables = [{} for _ in rows[0]]
    for index, row in enumerate(rows):
        for table, value in zip(tables, row):
            table[value] = table.get(value, 0) | (1 << index)
    return [list(t.values()) for t in tables]


def min_depth(n, tests, yes):
    @cache
    def depth(mask):
        if not mask & yes or not mask & ~yes:
            return 0
        return 1 + min(max(depth(mask & group) for group in partition if mask & group)
                       for partition in tests if not any(mask & group == mask for group in partition))
    ans = depth((1 << n) - 1)
    depth.cache_clear()
    return ans


def decision(n, tests, yes, bound):
    # Store possibilities as a rectangle of two subsets. Alternate between
    # "some question" and "every possible answer", at a prescribed depth.
    full = (1 << n) - 1
    positive = [(yes >> (i * n)) & full for i in range(n)]

    @cache
    def possible(a, b, steps):
        keep, reject = False, False
        left = a
        while left and not (keep and reject):
            i = (left & -left).bit_length() - 1
            keep |= bool(b & positive[i])
            reject |= bool(b & ~positive[i])
            left &= left - 1
        if not (keep and reject):
            return True
        if not steps:
            return False
        for first, current in ((True, a), (False, b)):
            for parts in tests:
                ways = [current & r for r in parts if current & r]
                if len(ways) == 1:
                    continue
                if all(possible(z if first else a, b if first else z, steps - 1) for z in ways):
                    return True
        return False

    assert possible(full, full, bound)
    assert not possible(full, full, bound - 1)
    possible.cache_clear()


def main():
    assert __debug__
    rows = restrictions()
    pairs = list(product(rows, repeat=2))
    direct = groups([a + b for a, b in pairs])
    one = groups(rows)
    print("directions", len(rows), "pairs", len(pairs))
    for g in isometries(2):
        yes = sum(1 << index for index, (a, b) in enumerate(pairs) if enters(g, a, b))
        bound = min_depth(len(pairs), direct, yes)
        decision(len(rows), one, yes, bound)
        print("".join(map(str, g)), yes.bit_count(), bound)


if __name__ == "__main__":
    main()
