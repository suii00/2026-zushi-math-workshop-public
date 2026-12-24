"""Enumerate all 0-, 1-, and 2-column signatures of nine-bit pass-Nim prefixes."""

import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "research-round-4/pass"))
from make_certificate import pass_table

HEADS = 512
COUNT = 366129
OFFSETS = (0, 1, 9)


def signature(table, a, b, c):
    """Compute one packed signature directly from 1+4+16 completion queries."""
    mask = 0
    for d, offset in enumerate(OFFSETS):
        width = 1 << d
        for i in range(width):
            for j in range(width):
                completion = table[width*a+i][width*b+j]
                if completion // width == c:
                    bit = offset + (width*width - 1 - width*i - j)*width + completion % width
                    mask |= 1 << bit
    return mask


def scan(table):
    """Visit every accepted continuation, keeping the original input lane order."""
    masks = {}
    for d, offset in enumerate(OFFSETS):
        width = 1 << d
        side = HEADS*width
        for a in range(side):
            row = table[a]
            major = (a // width) << 18
            tail = (width*width - 1 - (a % width)*width)*width + offset
            for b in range(side):
                c = row[b]
                if c < side:
                    q = major | ((b // width) << 9) | (c // width)
                    bit = tail - (b % width)*width + c % width
                    masks[q] = masks.get(q, 0) | (1 << bit)
        print(f"lengths 0 through {d}: {len(masks)} nonzero prefixes", flush=True)
    return masks


def read_records(path):
    rows = []
    with path.open(encoding="ascii") as source:
        for line in source:
            code, key = line.split()
            rows.append((int(code), int(key, 16)))
    if len(rows) != COUNT:
        raise ValueError(f"expected {COUNT} representative rows")
    if any(not (0 <= code < 1 << 27 and 0 <= key < 1 << 73) for code, key in rows):
        raise ValueError("representative code or signature is out of range")
    if any(left[1] >= right[1] for left, right in zip(rows, rows[1:])):
        raise ValueError("signatures must be strictly increasing")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", type=Path, help="write witnesses as prefix code and hexadecimal signature")
    args = parser.parse_args()
    table = pass_table(4*HEADS)
    masks = scan(table)
    assert HEADS - 1 not in masks and signature(table, 0, 0, HEADS - 1) == 0
    representatives = {0: HEADS - 1}
    for code, key in masks.items():
        if key not in representatives or code < representatives[key]:
            representatives[key] = code
    assert len(representatives) == COUNT
    args.records.parent.mkdir(parents=True, exist_ok=True)
    with args.records.open("w", encoding="ascii") as output:
        for key, code in sorted(representatives.items()):
            output.write(f"{code}\t{key:x}\n")
    print(f"{len(representatives)} signatures including zero on {HEADS}^3 prefixes", flush=True)


if __name__ == "__main__":
    main()
