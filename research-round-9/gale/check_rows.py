"""Compare all archived B=31 row codes with the game solved by legal moves."""
from collections import Counter
from math import comb
from pathlib import Path
import re
import sys
from zipfile import ZipFile

from verify import ARCHIVE

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "research-round-3/gale"))
from check_box17 import losing_table


def rank(a, b, c):
    return comb(c + 1, 3) + comb(b, 2) + a - 1


def main():
    with ZipFile(ARCHIVE) as archive:
        name = "lean/problem02-gale-lower-bound/round4/RowArray31.lean"
        source = archive.read(name).decode()
    codes = list(map(int, re.search(r"#\[([0-9,\s]+)\]", source).group(1).split(",")))
    assert len(codes) == comb(33, 3)
    tiles = {(0, 15), (15, 15), (30, 30)}
    counts = Counter()
    losing = Counter()
    table = losing_table(31)
    for piles, expected in table.items():
        a, b, c, d = piles
        if c == 0:
            actual = True
        elif b == 0:
            actual = False
        elif a == 0:
            actual = codes[rank(b, c, d)] == 1
        else:
            actual = codes[rank(a, b, c)] == d + 2
        if actual != expected:
            raise ValueError(f"Row mismatch at {piles}")
        if (a, b) in tiles:
            counts[a, b] += 1
            losing[a, b] += expected
    print(f"{len(codes)} codes; all {len(table)} sorted positions agree with legal-move DP")
    for tile in sorted(tiles):
        print(f"{tile}: positions={counts[tile]} losing={losing[tile]}")


if __name__ == "__main__":
    main()
