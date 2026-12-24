"""Recompute the archived 4-column groups with suffixes in original order."""

import argparse
import gzip
from pathlib import Path
import struct

from archive_base import COUNT, pass_table, rank, read_records, signature
from archive_three import COUNT3, GROUPS3, profile, rank512
from verify_three10 import read_rows

GROUPS4 = 12120
COUNT4 = 105231


def profile4(table, a, b, c):
    mask = 0
    if a < 256 and b < 256:
        return profile(table, (a << 20) | (b << 10) | c, 16)
    if a < 256 and c < 256:
        for u in range(16):
            for k in range(16):
                move = table[16*a+u][16*c+k]
                if move // 16 == b:
                    v = move % 16
                    mask |= 1 << ((255 - (16*u+v))*16+k)
        return mask
    assert b < 256 and c < 256
    for v in range(16):
        for k in range(16):
            move = table[16*b+v][16*c+k]
            if move // 16 == a:
                u = move % 16
                mask |= 1 << ((255 - (16*u+v))*16+k)
    return mask


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("base_records", type=Path)
    parser.add_argument("three_records", type=Path)
    parser.add_argument("four_records", type=Path)
    args = parser.parse_args()
    table = pass_table(4096)
    base = read_records(args.base_records)
    owners, three = read_rows(args.three_records)
    split_owners = set(owners)
    args.four_records.parent.mkdir(parents=True, exist_ok=True)
    rows = 0
    last_parent = -1
    arm_counts = [0, 0, 0]
    with gzip.open(args.archive, "rb") as source, args.four_records.open("w", encoding="ascii") as target:
        header = struct.unpack("<IIII", source.read(16))
        assert header == (0x34303936, COUNT, GROUPS3, GROUPS4)
        source.seek(16+4*COUNT)
        for _ in range(GROUPS3):
            _, count = struct.unpack("<II", source.read(8))
            source.read(4*count)
        for group in range(GROUPS4):
            parent, count = struct.unpack("<II", source.read(8))
            assert last_parent < parent < COUNT+COUNT3 and count >= 2
            last_parent = parent
            if parent < COUNT:
                assert parent not in split_owners
                owner, longer = parent, None
            else:
                entry = three[parent-COUNT]
                owner, longer = owners[entry % (1 << 16)], entry >> 46
            values = []
            for (code,) in struct.iter_unpack("<I", source.read(4*count)):
                a, b, c = code >> 20, (code >> 10) & 1023, code & 1023
                assert max(a, b, c) < 512 and sum(p < 256 for p in (a, b, c)) >= 2
                assert rank(signature(table, a, b, c)) == base[owner] >> 30
                if longer is not None:
                    assert rank512(profile(table, code, 8)) == longer
                arm = 0 if a < 256 and b < 256 else 1 if a < 256 else 2
                arm_counts[arm] += 1
                values.append((profile4(table, a, b, c), code))
            values.sort()
            assert len(values) == count and all(a[0] < b[0] for a, b in zip(values, values[1:]))
            for key, code in values:
                target.write(f"{group}\t{parent}\t{code}\t{key:x}\n")
                rows += 1
        assert source.read(1) == b""
    assert rows == COUNT4
    print(f"recomputed {rows} archived four-column keys across {GROUPS4} parent groups")
    print(f"table lookup arms AB, AC, BC: {arm_counts}")


if __name__ == "__main__":
    main()
