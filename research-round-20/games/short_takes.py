"""Certify the Z_9 refinement and compare the joint rule with direct play."""
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "research-round-17/03-global-fibonacci"))
from verify_tiling import construct, prefix, SPECIAL

BOUND = 30000
F = [0, 1]
while F[-1] <= BOUND + 8:
    F.append(F[-1] + F[-2])


@lru_cache(None)
def indices(n):
    digits = []
    for j in range(len(F)-1, 1, -1):
        if F[j] <= n:
            digits.append(j)
            n -= F[j]
    assert n == 0
    return digits[::-1]


def refine():
    tiles, shifts = construct()
    total = ordinary = peaks = 0
    for left, right in ("SO", "OS", "OE", "ES"):
        for key, row in tiles[right].items():
            predicted = {}
            if key != SPECIAL:
                delta = shifts[key]
                for tag, start in ((left, -len(tiles[left][key])), (right, 0)):
                    for t in range(len(tiles[tag][key])):
                        js = indices(t)
                        if js and js[0] < 9:
                            continue
                        def shift(i):
                            if i >= len(js):
                                return delta[tag]
                            return delta["O" if js[i] % 2 else "E"]
                        u = start + 8 + t + shift(0)
                        if 0 <= u < len(row):
                            assert u not in predicted
                            predicted[u] = F[js[0]] + shift(0) - shift(1) if js else None
            for u, value in enumerate(row):
                total += 1
                if u in predicted:
                    assert value == predicted[u]
                    if value is None:
                        peaks += 1
                    else:
                        assert value > 22
                        ordinary += 1
                else:
                    assert value is not None and value <= 22
    print("adjacent-tile cells", total, "old peaks", peaks, "new peaks", ordinary)
    boundary = {tag: tiles[tag][6, 6][21] for tag in "SOE"}
    assert boundary == {"S": 1, "O": 21, "E": 1}
    print("d=10, e=31, (6,6) after smaller take", boundary)


def wins_special(d, e, parity):
    q = e-d
    for t in (q-1, q, q+1):
        js = indices(t)
        if not js or js[0] < 9:
            continue
        j = js[0]
        if t + j % 2 - parity == q:
            other = js[1] % 2 if len(js) > 1 else parity
            return F[j] + j % 2 - other > 2*d
    return False


def compare():
    # This table comes from the legal move recursion, without shifted markers.
    rows = prefix(BOUND+1)
    checked = 0
    for e in [*range(12, 130), 187, 188, 305, 493, 798, 2000]:
        standard = [F[indices(e-d)[0]] > 2*d for d in range(11, e)]
        special = [[wins_special(d, e, p) for d in range(11, e)] for p in (0, 1)]
        assert not any(x and y for x, y in zip(*special))
        for key, row in rows.items():
            for u in range(max(602, 2*e+64), BOUND-e+1):
                if row[u] <= 2*e:
                    continue
                assert key != SPECIAL
                expected = standard
                if key == (4, 6):
                    parities = [p for p in (0, 1) if (js := indices(u-9-p))
                                and js[0] >= 9 and js[0] % 2 == p]
                    assert len(parities) == 1
                    expected = special[parities[0]]
                for d, win in enumerate(expected, 11):
                    assert (row[u+e-d] > 2*d) == win, (key, u, d, e)
                    checked += 1
    print("direct joint checks", checked)


if __name__ == "__main__":
    refine()
    compare()
