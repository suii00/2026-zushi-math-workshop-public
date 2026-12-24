"""Verify the exact checkTile local recurrence on ALL 528 tiles (a,b) with 0<=a<=b<=31
using the archived RowArray31.lean table, and measure per-tile sizes."""
from collections import Counter
from math import comb
from pathlib import Path
import re
import sys
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / "research-round-4/gale/gale-round4.zip"


def rank(a, b, c):
    return comb(c + 1, 3) + comb(b, 2) + a - 1


def classify_with(codes, a, b, c, d):
    if c == 0:
        return True
    if b == 0:
        return False
    if a == 0:
        return codes[rank(b, c, d)] == 1
    return codes[rank(a, b, c)] == d + 2


def sorted_moves(a, b, c, d):
    moves = []
    for np in range(a):
        moves.append((np, b, c, d))
    for np in range(b):
        moves.append(tuple(sorted((a, np, c, d))))
    for np in range(c):
        moves.append(tuple(sorted((a, b, np, d))))
    for np in range(d):
        moves.append(tuple(sorted((a, b, c, np))))
    return moves


def main():
    with ZipFile(ARCHIVE) as archive:
        source = archive.read("lean/problem02-gale-lower-bound/round4/RowArray31.lean").decode()
    codes = list(map(int, re.search(r"#\[([0-9,\s]+)\]", source).group(1).split(",")))
    assert len(codes) == comb(33, 3) == 5456
    assert all(0 <= x < 64 for x in codes)

    # Check EVERY tile (a, b) with 0 <= a <= b <= 31 (528 tiles, 52,360 positions)
    tile_stats = []
    total_pos = 0
    total_losing = 0
    for a in range(32):
        for b in range(a, 32):
            pos_cnt = 0
            los_cnt = 0
            for c in range(b, 32):
                for d in range(c, 32):
                    pos_cnt += 1
                    lhs = classify_with(codes, a, b, c, d)
                    if c == 0:
                        rhs = True
                    else:
                        rhs = all(not classify_with(codes, *y) for y in sorted_moves(a, b, c, d))
                    if lhs != rhs:
                        raise AssertionError(f"Tile ({a},{b}) failed local recurrence at {(a,b,c,d)}: {lhs} != {rhs}")
                    if lhs:
                        los_cnt += 1
            total_pos += pos_cnt
            total_losing += los_cnt
            tile_stats.append((pos_cnt, a, b, los_cnt))

    print(f"Verified all 528 tiles (0<=a<=b<=31): total_positions={total_pos}, total_losing={total_losing}")
    tile_stats.sort(reverse=True)
    print("Top 12 heaviest tiles (positions, a, b, losing):")
    for row in tile_stats[:12]:
        print(" ", row)
    # Count tiles with <= 160 positions vs > 160
    small = sum(1 for p, *_ in tile_stats if p <= 160)
    print(f"Tiles with <=160 positions: {small}/528; tiles with >160 positions: {528 - small}/528")


if __name__ == "__main__":
    main()
