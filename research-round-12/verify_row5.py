"""Independent mex and legal-move checks for the row-5 pass-Nim formula.

Run from the repository root: python3 -B research-round-12/verify_row5.py
The finite checks support, but do not replace, the block induction in
candidates-01-05.md.
"""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "problems/04-nim-with-a-pass"))
from verify_group_boundary import losing


LIMIT = 264  # permits a comparison b -> b+8 for every b <= 255
STARTS = (1, 3, 9, 10, 10, 20)
EXPECTED_ROW5_BLOCK = (21, 20, 25, 26, 27, 22, 23, 24)


def mex(banned):
    value = 0
    while value in banned:
        value += 1
    return value


def compute_rows():
    rows = []
    for a in range(6):
        row = []
        used = set()
        for b in range(LIMIT):
            banned = used | {rows[i][b] for i in range(a)}
            if a or b:
                banned.add(a ^ b)
            value = mex(banned)
            row.append(value)
            used.add(value)
        rows.append(row)
    return rows


def main():
    rows = compute_rows()
    for a, start in enumerate(STARTS):
        row = rows[a]
        assert set(row[:start]) == set(range(start)), (a, "prefix")
        assert set(row[start:start + 8]) == set(range(start, start + 8)), (a, "block")
        assert all(row[b + 8] == row[b] + 8 for b in range(start, 256)), (
            a, "period"
        )
        print(f"row {a}: start={start}, first block={row[start:start + 8]}")

    row5 = rows[5]
    assert tuple(row5[20:28]) == EXPECTED_ROW5_BLOCK
    assert row5[:20] == [
        6, 5, 3, 2, 8, 1, 0, 9, 4, 7,
        14, 15, 13, 12, 10, 11, 18, 19, 16, 17,
    ]

    checked = 0
    for b in range(5, 21):
        for c in range(b, 31):
            assert losing((5, b, c), True) == (c == row5[b]), (b, c)
            checked += 1
    print(f"row 5: period-8 identity checked for 20 <= b <= 255")
    print(f"independent legal-move positions checked: {checked}")


if __name__ == "__main__":
    main()
