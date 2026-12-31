"""Check the rounded grid construction by exact positions, including long words."""

from bisect import bisect_right
from itertools import product
from random import Random

rng = Random(170114)


def rule(left, right, u):
    a, b = left
    c, d = right
    assert a < b == c < d
    x, y = b - a, d - b
    assert max(x, y) <= 2 * min(x, y)
    if 2 * (d - a) >= u + 2:
        assert u * abs(x - y) <= 2 * (x + y)
    else:
        assert abs(x - y) <= 1
    return a, d


def halves(a, b, u):
    if b == a + 1:
        return a, b
    m = (a + b) // 2
    return rule(halves(a, m, u), halves(m, b, u), u)


def fine(pieces, grids, u, q):
    H = 2 * u * u * q
    a, D = min(pieces), sum(pieces)
    assert a >= 2 * u * u and max(pieces) <= q * a
    M = 1
    while M * a < u * D:
        M *= 2
    assert u * D <= M * a < 2 * u * D
    m = [n * M // D for n in pieces]
    rest = M - sum(m)
    for i, n in enumerate(pieces):
        if rest and n * M % D:
            m[i] += 1
            rest -= 1
    assert rest == 0 and sum(m) == M
    parts = []
    offset = 0
    for n, count, grid in zip(pieces, m, grids, strict=True):
        assert grid[0] == 0 and grid[-1] == n
        assert all(0 < y - x <= max(1, n // H) for x, y in zip(grid, grid[1:]))
        assert count >= u
        p = 0
        for j in range(1, count + 1):
            k = bisect_right(grid, (n * j) // count) - 1
            assert p < k
            x, y = grid[p], grid[k]
            assert (u - 2) * D <= u * M * (y - x) <= (u + 2) * D
            parts.append((offset + x, offset + y))
            p = k
        assert grid[p] == n
        offset += n
    while len(parts) > 1:
        assert len(parts) % 2 == 0
        parts = [rule(x, y, u) for x, y in zip(parts[::2], parts[1::2], strict=True)]
    assert parts == [(0, D)]
    return M


def grid(n, u, q, mode):
    # Enumerate the frontier of an actual ordered tree down to this threshold.
    H = 2 * u * u * q
    stack, coords = [n], [0]
    while stack:
        size = stack.pop()
        if size == 1 or H * size <= n:
            coords.append(coords[-1] + size)
            continue
        low = (size + q - 1) // q
        cut = (low, size - low, size // 2, rng.randint(low, size - low))[mode]
        assert max(cut, size - cut) <= (q - 1) * min(cut, size - cut)
        stack.extend((size - cut, cut))
    sizes = [b - a for a, b in zip(coords, coords[1:])]
    assert len(sizes) < q * H and coords[-1] == n
    assert min(sizes) * q * H > n
    assert max(sizes) <= min(sizes) * q
    return coords


def all_intervals(n, u, q):
    gridpoints = grid(n, u, q, 3)
    assert len(gridpoints) == n + 1
    table = {}
    for size in range(1, n + 1):
        for i in range(n - size + 1):
            j = i + size
            if 2 * size >= u:
                k = (i + j) // 2
                result = rule(table[i, k], table[k, j], u)
            else:
                result = halves(i, j, u)
            assert result == (i, j)
            table[i, j] = result
    return len(table)


def main():
    assert __debug__
    print("short", sum(all_intervals(n, u, 3) for u in (6, 8, 20)
                       for n in range(1, 50)))
    for q, u in product((3, 4, 9), (6, 8, 12)):
        count = expanded = wide = peak = 0
        H = 2 * u * u * q
        for n, mode in product((H * H * q, H * H * q + 1, 2**55 + 29), range(4)):
            outer = grid(n, u, q, mode)
            sizes = [b - a for a, b in zip(outer, outer[1:])]
            d = max(sizes)
            for _ in range(50):
                i = rng.randrange(len(sizes) - 1)
                k = min(len(sizes) - i, rng.randint(2, u * q))
                end = i + k
                D = outer[end] - outer[i]
                if 2 * D >= u * d:
                    pos = bisect_right(outer, (outer[i] + outer[end]) // 2)
                    j = min((pos - 1, pos), key=lambda y:
                            abs(2 * outer[y] - outer[i] - outer[end]))
                    assert rule((outer[i], outer[j]), (outer[j], outer[end]), u)
                    wide += 1
                    continue
                cells = sizes[i:end]
                inner = [grid(s, u, q, rng.randrange(4)) for s in cells]
                used = fine(cells, inner, u, q)
                assert used < u * u * q
                peak = max(peak, used)
                count += 1
                expanded += used
        assert count and wide
        print(q, u, wide, count, expanded, peak)


if __name__ == "__main__":
    main()
