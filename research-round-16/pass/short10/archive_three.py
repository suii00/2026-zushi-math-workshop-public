"""Recompute the archived 3-column refinements in archived group order."""

import argparse
import gzip
from pathlib import Path
import struct

from archive_base import COUNT, pass_table, rank, read_records, signature

GROUPS3 = 58688
COUNT3 = 673441


def profile(table, code, width):
    a, b, c = code >> 20, (code >> 10) & 1023, code & 1023
    mask = 0
    for u in range(width):
        for v in range(width):
            last = table[a*width+u][b*width+v]
            if last // width == c:
                bit = (width*width - 1 - u*width - v)*width + last % width
                mask |= 1 << bit
    return mask


def rank512(mask):
    rank = 0
    for i in range(8):
        rank = (rank << 64) | ((mask >> (64*i)) & ((1 << 64) - 1))
    return rank


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("base_records", type=Path)
    parser.add_argument("three_records", type=Path)
    args = parser.parse_args()
    table = pass_table(4096)
    base = read_records(args.base_records)
    args.three_records.parent.mkdir(parents=True, exist_ok=True)
    rows = 0
    last_owner = -1
    with gzip.open(args.archive, "rb") as source, args.three_records.open("w", encoding="ascii") as target:
        header = struct.unpack("<IIII", source.read(16))
        assert header == (0x34303936, COUNT, GROUPS3, 12120)
        source.seek(16+4*COUNT)
        for group in range(GROUPS3):
            owner, count = struct.unpack("<II", source.read(8))
            assert last_owner < owner < COUNT and count >= 2
            last_owner = owner
            expected = base[owner] >> 30
            previous = -1
            for (code,) in struct.iter_unpack("<I", source.read(4*count)):
                a, b, c = code >> 20, (code >> 10) & 1023, code & 1023
                assert max(a, b, c) < 512
                assert rank(signature(table, a, b, c)) == expected
                key = rank512(profile(table, code, 8))
                assert key > previous
                previous = key
                target.write(f"{group}\t{owner}\t{code}\t{key:x}\n")
                rows += 1
    assert rows == COUNT3
    print(f"recomputed {rows} archived 3-column keys, refining {GROUPS3} ten-bit base groups")


if __name__ == "__main__":
    main()
