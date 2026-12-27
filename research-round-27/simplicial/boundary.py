"""Check the CN(6,2) boundary theorem by generating all legal predecessors."""
from functools import cache
from itertools import product

SIDE = 15


@cache
def grundy(x, c, z):
    """Evaluate the three-vertex path from its legal moves."""
    options = {grundy(i, j, z) for i in range(x + 1) for j in range(c + 1)
               if i < x or j < c}
    options.update(grundy(x, i, j) for i in range(c + 1) for j in range(z + 1)
                   if i < c or j < z)
    g = 0
    while g in options:
        g += 1
    return g


def boundary(a, x, c, z, e, y):
    assert y == x + c + z
    if a == e == 0:
        return grundy(x, c, z) == y
    return x == z == 0 and a == e and a % (1 << c.bit_length()) == 0


def main():
    # Earlier P positions mark every position having a move to one of them.
    winning = bytearray(SIDE**6)
    weights = [SIDE**i for i in reversed(range(6))]
    total_p = equal = equal_p = 0
    for index, heaps in enumerate(product(range(SIDE), repeat=6)):
        a, x, c, z, e, y = heaps
        if y == x + c + z:
            equal += 1
            assert boundary(*heaps) == (not winning[index]), heaps
            equal_p += not winning[index]
        if winning[index]:
            continue
        total_p += 1
        assert y <= x + c + z, heaps
        if a == c == e == 1:
            assert abs(x-z) <= y <= x+z, heaps
        for i in range(6):
            j = (i + 1) % 6
            for s in range(SIDE - heaps[i]):
                base = index + s * weights[i]
                for t in range(int(s == 0), SIDE - heaps[j]):
                    winning[base + t * weights[j]] = 1

    for heaps in [(1, 11, 1, 3, 1, 14), (1, 14, 1, 3, 1, 11)]:
        assert not winning[sum(x*w for x, w in zip(heaps, weights))]
    print("positions", len(winning), "P", total_p)
    print("boundary", equal, "P", equal_p)


if __name__ == "__main__":
    main()
