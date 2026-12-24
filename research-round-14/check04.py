"""Check the row-6 pass-Nim block and compare with legal moves.

Run: python3 -B research-round-14/check04.py
"""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "problems/04-nim-with-a-pass"))
from verify_group_boundary import losing


def mex(values):
    n = 0
    while n in values:
        n += 1
    return n


def main():
    rows = []
    for a in range(7):
        row = []
        seen = set()
        for b in range(512):
            banned = seen | {rows[i][b] for i in range(a)}
            if a or b:
                banned.add(a ^ b)
            value = mex(banned)
            row.append(value)
            seen.add(value)
        rows.append(row)

    row = rows[6]
    assert set(row[:18]) == set(range(18))
    assert row[18:26] == [22, 23, 24, 25, 18, 19, 20, 21]
    def row6_formula(b):
        block, offset = divmod(b - 18, 8)
        return 18 + 8 * block + (offset ^ 4)

    assert all(row[b] == row6_formula(b) for b in range(18, 512))
    assert all(row[b + 8] == row[b] + 8 for b in range(17, 504))
    assert all(rows[a][b + 8] == rows[a][b] + 8 for a in range(6) for b in range(26, 504))

    checked = 0
    for b in range(6, 29):
        for c in range(b, 41):
            assert losing((6, b, c), True) == (c == row[b]), (b, c)
            checked += 1
    print("row 6: prefix 0..17 permuted; block 18..25 =", row[18:26])
    print("F(6,b)=18+8q+(r xor 4), b=18+8q+r, 0<=r<8, for 18<=b<512")
    print("legal positions checked:", checked)


if __name__ == "__main__":
    main()
