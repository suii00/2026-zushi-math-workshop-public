"""Replay the complete nine-bit signature set and compare the older ten-bit record."""

import argparse
from array import array
import gzip
from pathlib import Path
import struct
import sys

from enumerate import HEADS, OFFSETS, ROOT, pass_table, read_records, signature

sys.path.insert(0, str(ROOT / "research-round-2/games-sequences"))
from pass_states import independent_masks


def reversed_lanes(mask, width):
    packed = 0
    for i in range(width*width):
        packed = (packed << width) | ((mask >> (i*width)) & ((1 << width) - 1))
    return packed


def sorted_replay(rows):
    replies = {}
    for d, offset in enumerate(OFFSETS):
        width = 1 << d
        for (a, b, c), mask in independent_masks(HEADS*width, width).items():
            code = (a << 18) | (b << 9) | c
            replies[code] = replies.get(code, 0) | (reversed_lanes(mask, width) << offset)
        print(f"sorted legal-move DP through width {width}: {len(replies)} nonzero prefixes", flush=True)
    for code, mask in rows:
        assert replies.get(code, 0) == mask, (code, mask)
    observed = {0, *replies.values()}
    assert observed == {mask for _, mask in rows}
    return observed


def archived_comparison(archive, present):
    with gzip.open(archive, "rb") as source:
        magic, count, _, _ = struct.unpack("<IIII", source.read(16))
        assert magic == 0x34303936 and count == 1125517
        headers = array("I")
        assert headers.itemsize == 4
        headers.frombytes(source.read(4*count))
        if sys.byteorder != "little":
            headers.byteswap()
        assert len(headers) == count
    table = pass_table(4096)
    previous = {signature(table, q >> 20, (q >> 10) & 1023, q & 1023) for q in headers}
    assert len(previous) == count and present <= previous
    print(f"archived ten-bit base: all {count} distinct keys replayed; all nine-bit keys included")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", type=Path)
    parser.add_argument("--archive", type=Path, help="archived witnesses_4096.bin.gz")
    args = parser.parse_args()
    rows = read_records(args.records)
    observed = sorted_replay(rows)
    print(f"all {len(rows)} chosen prefix/signature pairs checked, every key recovered")
    if args.archive is not None:
        archived_comparison(args.archive, observed)


if __name__ == "__main__":
    main()
