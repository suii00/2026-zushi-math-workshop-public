"""Find short response masks from wider heads outside the archived base domain."""

import argparse
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"short10"))
from archive_base import pass_table, rank, read_records

SIDE = 4096
SMALL_HEAD = 1024


def scan(table):
    replies = {}
    for width, offset in ((1, 0), (2, 1), (4, 9)):
        limit = SMALL_HEAD*width
        bits = {}
        for u in range(width):
            for v in range(width):
                for w in range(width):
                    orders = ((w, u, v), (u, w, v), (u, v, w))
                    bits[u, v, w] = tuple(
                        1 << (offset + (width*width-1-width*x-y)*width+z) for x, y, z in orders)
        hits = 0
        for a in range(limit):
            row = table[a]
            for b in range(limit):
                c = row[b]
                if c < limit:
                    continue
                hits += 1
                x, y, z = a//width, b//width, c//width
                orders = ((z, x, y), (x, z, y), (x, y, z))
                for head, bit in zip(orders, bits[a%width, b%width, c%width]):
                    replies[head] = replies.get(head, 0) | bit
        print(f"suffix width {width.bit_length()-1}: {hits} outlying completions, "
              f"{len(replies)} nonzero heads so far", flush=True)
    return replies


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base_records", type=Path, help="archived base TSV from archive_base.py")
    parser.add_argument("witnesses", type=Path, help="output TSV of three head coordinates and archived key rank")
    args = parser.parse_args()
    old_keys = {row >> 30 for row in read_records(args.base_records)}
    new = {}
    for head, mask in scan(pass_table(SIDE)).items():
        key = rank(mask)
        if key not in old_keys:
            new[key] = min(head, new.get(key, head))
    by_arm = Counter(axis for head in new.values() for axis, value in enumerate(head)
                     if value >= SMALL_HEAD)
    args.witnesses.parent.mkdir(parents=True, exist_ok=True)
    with args.witnesses.open("w", encoding="ascii") as destination:
        for key, head in sorted(new.items()):
            print(*head, format(key, "x"), sep="\t", file=destination)
    print(f"disjoint novel keys: {len(new)}, by large coordinate {list(by_arm[i] for i in range(3))}")
    print(f"combined with the archived bound: {1833381+len(new)}")


if __name__ == "__main__":
    main()
