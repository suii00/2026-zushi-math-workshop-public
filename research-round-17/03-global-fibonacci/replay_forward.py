"""Alternate finite verification by scattering every target to its sources.

No dependency on verify_tiling.py.  All 49 ordered (a,b) pairs are used.
Stored values are the number of stones in the minimum winning move.
"""

from itertools import product

if not __debug__:
    raise SystemExit("Run without -O")

INF = 10**9  # above twice the largest displacement tested here
PAIRS = list(product(range(7), repeat=2))
CUTS = dict(P=(0, 369), S=(369, 602), O=(602, 979), E=(979, 1356))
LIMITS = dict(P=(INF, INF), S=(360, 394), O=(593, INF), E=(593, INF))


def replay(end, boundary=0, template=None, required=None):
    # When required is present, a flagged cell is a peak.
    win = {(a, b): [INF] * end for a, b in PAIRS}
    for x in range(end):
        for a, b in PAIRS:
            key = a, b
            v = win[key][x]
            if required is not None:
                peak = required[key][x] is None
                if x >= boundary:
                    expected = INF if peak else required[key][x]
                    assert v == expected, (a, b, x, v, expected)
                v = template[key][x]
            else:
                peak = False
            reach = (v-1)//2
            for y in range(x+1, min(end, x+reach+1)):
                if peak and required[key][y] is None:
                    continue  # the only transitions proved by the separation lemma
                win[key][y] = min(win[key][y], y-x)
            for h in range(a+1, min(7, a+reach+1)):
                win[h, b][x] = min(win[h, b][x], h-a)
            for h in range(b+1, min(7, b+reach+1)):
                win[a, h][x] = min(win[a, h][x], h-b)
    return win


def main():
    raw = replay(1356)
    parts = {}
    for letter, (start, stop) in CUTS.items():
        pieces = {k: raw[k][start:stop] for k in PAIRS}
        parts[letter] = pieces
        for k, data in pieces.items():
            a, b = sorted(k)
            outliers = [x for x, v in enumerate(data) if v > 256]
            if (a, b) == (3, 4):
                assert not outliers
                continue
            c = raw[k].index(INF)
            shift = {(1, 6): 16, (3, 6): 18, (4, 6): 9 + int(letter == "O"),
                     (6, 6): -8}.get((a, b), c)
            assert abs(c-shift) <= 17
            anchor = c if letter == "P" else shift+8
            assert outliers == [anchor]
            lower, upper = LIMITS[letter]
            assert lower <= data[anchor] <= upper
            data[anchor] = None
    for left, right in ("PS", "SO", "OS", "OE", "ES"):
        required = {k: parts[left][k]+parts[right][k] for k in PAIRS}
        boundary = len(parts[left][0, 0])
        width = len(required[0, 0])
        assert boundary >= 127
        for values in required.values():
            assert all(v is None or v <= x for x, v in enumerate(values) if x >= boundary)
        for mode in (0, 1):
            template = {}
            for k, values in required.items():
                template[k] = [v if v is not None else LIMITS[left if x < boundary else right][mode]
                               for x, v in enumerate(values)]
            replay(width, boundary, template, required)
        print(f"{left}{right} OK for all {49*(width-boundary)} ordered cells and both limits")


if __name__ == "__main__":
    main()
