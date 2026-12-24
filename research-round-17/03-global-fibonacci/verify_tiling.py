"""Finite certificate and query algorithm for three-pile Global Fibonacci Nim.

Run with Python 3, without -O. No libraries outside the standard library.
The accompanying proof supplies the unbounded peak-to-peak comparisons.
"""
import argparse
from math import inf

if not __debug__:
    raise SystemExit("The verifier needs assertions. Run without -O.")

ROWS = [(a, b) for a in range(7) for b in range(a, 7)]
STOPS = {"P": (0, 369), "S": (369, 602), "O": (602, 979), "E": (979, 1356)}
EDGES = ("PS", "SO", "OS", "OE", "ES")
SPECIAL = (3, 4)
BOUNDS = {"P": (inf, inf), "S": (360, 394), "O": (593, inf), "E": (593, inf)}
M = 256
D = 17


def side_options(a, b):
    for u, w in ((a, b), (b, a)):
        for d in range(1, u + 1):
            yield d, (min(u-d, w), max(u-d, w))


def prefix(end):
    # First winning take, evaluated directly from the three allowed heaps.
    out = {}
    for key in ROWS:
        a, b = key
        row = []
        for n in range(end):
            for d in range(1, max(b, n) + 1):
                if ((d <= a and out[a-d, b][n] > 2*d)
                        or (d <= b and out[min(a, b-d), max(a, b-d)][n] > 2*d)
                        or (d <= n and row[n-d] > 2*d)):
                    row.append(d)
                    break
            else:
                row.append(inf)
        out[key] = row
    return out


def offsets(row, c):
    # The input is a row with a complement, c is that complement.
    even, odd = {(1, 6): (16, 16), (3, 6): (18, 18),
                 (4, 6): (9, 10), (6, 6): (-8, -8)}.get(row, (c, c))
    return {"P": c, "S": even, "O": odd, "E": even}


def construct():
    direct = prefix(STOPS["E"][1])
    tiles = {j: {} for j in STOPS}
    shifts = {}
    for key in ROWS:
        row = direct[key]
        cs = [i for i in range(369) if row[i] == inf]
        assert len(cs) == (0 if key == SPECIAL else 1)
        if key != SPECIAL:
            delta = offsets(key, cs[0])
            assert max(delta.values()) - min(delta.values()) <= D
            shifts[key] = delta
        for j, (start, end) in STOPS.items():
            tile = row[start:end]
            if key != SPECIAL:
                pos = shifts[key][j] + (0 if j == "P" else 8)
                assert 0 <= pos < len(tile)
                assert BOUNDS[j][0] <= tile[pos] <= BOUNDS[j][1]
                tile[pos] = None  # peak, to be filled by the parent rule
            assert all(v is None or 1 <= v <= M for v in tile)
            tiles[j][key] = tile
    return tiles, shifts


def check_edge(tiles, left, right):
    # A None on the target side is interpreted by both extreme bounds.
    # A None on the source side must have no short ordinary or side win.
    cells = peaks = 0
    for key in ROWS:
        first, second = tiles[left][key], tiles[right][key]
        both = first + second
        for u, v in enumerate(second):
            n = len(first) + u
            lower = upper = inf
            for d, target in side_options(*key):
                w = tiles[right][target][u]
                lo, hi = BOUNDS[right] if w is None else (w, w)
                if lo > 2*d:
                    lower = min(lower, d)
                if hi > 2*d:
                    upper = min(upper, d)
            # No ordinary value exceeds M. A move of M/2 cannot reach
            # a winning ordinary target because the inequality is strict.
            radius = (M-1)//2 if v is None else v
            assert radius <= n
            for d in range(1, radius+1):
                w = both[n-d]
                if v is None and w is None:
                    continue  # covered mathematically by the parent rule
                j = left if n-d < len(first) else right
                lo, hi = BOUNDS[j] if w is None else (w, w)
                if lo > 2*d:
                    lower = min(lower, d)
                if hi > 2*d:
                    upper = min(upper, d)
            expected = inf if v is None else v
            assert lower == upper == expected, (left, right, key, u, lower, upper, v)
            cells += 1
            peaks += int(v is None)
    return cells, peaks


def split_at(n, threshold):
    """Return the terms below threshold as one sum, then two lowest high terms."""
    fib = [1, 2]
    while fib[-1] <= n:
        fib.append(fib[-1] + fib[-2])
    first = second = None
    for i in range(len(fib)-1, -1, -1):
        if fib[i] < threshold:
            break
        if n >= fib[i]:
            n -= fib[i]
            second, first = first, i+2
    return n, first, second


def fib_value(i):
    a, b = 0, 1
    for _ in range(i):
        a, b = b, a+b
    return a


def kind(i):
    return "S" if i == 14 else ("O" if i % 2 else "E")


def evaluate(tiles, shifts, key, n):
    if n < 369:
        v = tiles["P"][key][n]
        return inf if v is None else v
    u, i, j = split_at(n+8, 377)
    t = kind(i)
    v = tiles[t][key][u]
    if v is not None:
        return v
    delta = shifts[key]
    return fib_value(i) + delta[t] - delta["P" if j is None else kind(j)]


# The compact rule for (6,6) uses only the following 86 entries after n=368.
SHORT = (1, 2, 3, 1, 3, 1, 7, 1, 1, 2, 5, 1, 2, 6, 1, 2, 1, 2, 4, 1)
ODD = SHORT + (21, 1, 1, 3, 1, 3, 1, 7, 1, 1, 2, 4, 1)
EVEN = (1, 1, 3, 1, 3, 1, 7, 1, 1, 2, 4, 1, 13, 1, 2, 3, 1, 3, 1, 20,
        1, 1, 2, 4, 1, 3, 1, 8, 1, 1, 2, 4, 1)


def check_six(tiles):
    key = (6, 6)
    small = [n for n, v in enumerate(tiles["P"][key]) if n > 6 and v == n]
    assert small == [12, 20, 33, 54, 88, 136, 228]
    for j in "SOE":
        block = tiles[j][key]
        assert block[0] is None and block[8] == 1
        for u, v in enumerate(block[1:], 1):
            e, i, _ = split_at(u, 34)
            if e == 0:
                expected = fib_value(i)
            else:
                if i is None:
                    word = ODD if j == "O" else EVEN
                else:
                    word = SHORT if i == 9 else (ODD if i % 2 else EVEN)
                expected = word[e-1]
            assert v == expected, (j, u, v, expected)
        assert all(v <= 233 for v in block[1:])
    return small


def check_small_formulas(tiles):
    # It suffices to test one representative x=F_j for each tile type.
    for j, (start, stop) in STOPS.items():
        for u, n in enumerate(range(start, stop)):
            _, i, h = split_at(n, 1)
            z = inf if i is None else fib_value(i)
            z2 = inf if h is None else fib_value(h)
            expected = 2 if z == 2 else (3 if (z, z2) == (1, 3) else 1)
            assert tiles[j][SPECIAL][u] == expected, (j, n, expected)
            for a in range(6):
                if a == 3 and z == 2:
                    expected = 1
                elif a == 5 and (z, z2) == (2, 5):
                    expected = 1
                elif a == 5 and z == 3:
                    expected = 2
                else:
                    expected = z
                if n == 0 or (j != "P" and u == 8):
                    assert tiles[j][a, a][u] is None and expected == z
                else:
                    assert tiles[j][a, a][u] == expected, (j, n, a, expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--query", type=int, nargs=3, metavar=("A", "B", "N"))
    parser.add_argument("--compare", type=int, default=0, metavar="N",
                        help="also compare 0..N inclusive with a direct recurrence")
    args = parser.parse_args()
    tiles, shifts = construct()
    print("Direct table: 28 rows, 0 <= n <= 1355")
    total = 0
    for edge in EDGES:
        cells, peaks = check_edge(tiles, *edge)
        total += cells
        print(f"{edge}: {cells} cells checked, including {peaks} peaks")
    print(f"All {total} local checks passed.")
    print("Full-take-only positions for 6 < n < 369:", check_six(tiles))
    print("Compact equal-six table checked.")
    check_small_formulas(tiles)
    print("Equal heaps <= 5 and the (3,4) rule checked.")
    if args.compare:
        raw = prefix(args.compare+1)
        for key in ROWS:
            for n, true in enumerate(raw[key]):
                assert evaluate(tiles, shifts, key, n) == true, (key, n, true)
        print(f"Extra direct comparison: {28*(args.compare+1)} entries agree.")
    if args.query:
        a, b, n = args.query
        if not (0 <= a <= 6 and 0 <= b <= 6 and 0 <= n):
            parser.error("require 0 <= A,B <= 6 and N >= 0")
        print("Minimum winning limit:", evaluate(tiles, shifts, (min(a, b), max(a, b)), n))


if __name__ == "__main__":
    main()
