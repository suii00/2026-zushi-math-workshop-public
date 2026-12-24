"""Recover the archived ten-bit base representatives and their exact keys."""

import argparse
from array import array
import gzip
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "short9"))
from enumerate import pass_table, signature

COUNT = 1125517


def archive_codes(path):
    with gzip.open(path, "rb") as source:
        magic, count, groups3, groups4 = struct.unpack("<IIII", source.read(16))
        if (magic, count, groups3, groups4) != (0x34303936, COUNT, 58688, 12120):
            raise ValueError("the archive header does not match the expected 4096 witness file")
        codes = array("I")
        assert codes.itemsize == 4
        codes.frombytes(source.read(4*count))
    if sys.byteorder != "little":
        codes.byteswap()
    if len(codes) != COUNT:
        raise ValueError("truncated representative section")
    return codes


def rank(mask):
    return ((mask & ((1 << 64) - 1)) << 9) | (mask >> 64)


def read_records(path):
    rows = []
    previous = -1
    with path.open(encoding="ascii") as source:
        for line in source:
            code, key = line.split()
            code, key = int(code), int(key, 16)
            if not (0 <= code < 1 << 30 and previous < key < 1 << 73):
                raise ValueError(f"invalid code or unordered rank on row {len(rows)}")
            rows.append((key << 30) | code)
            previous = key
    if len(rows) != COUNT:
        raise ValueError(f"expected {COUNT} records, read {len(rows)}")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("records", type=Path)
    args = parser.parse_args()
    table = pass_table(4096)
    previous = -1
    args.records.parent.mkdir(parents=True, exist_ok=True)
    with args.records.open("w", encoding="ascii") as output:
        for index, code in enumerate(archive_codes(args.archive)):
            if code >= 1 << 30:
                raise ValueError(f"invalid prefix on row {index}")
            key = rank(signature(table, code >> 20, (code >> 10) & 1023, code & 1023))
            if key <= previous:
                raise ValueError(f"archive rank is not strictly increasing at {index}")
            output.write(f"{code}\t{key:x}\n")
            previous = key
    print(f"recomputed {COUNT} distinct ten-bit keys in original archive order")


if __name__ == "__main__":
    main()
