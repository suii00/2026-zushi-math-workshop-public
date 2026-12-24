"""Replace archived short-key contributions using the fixed-row witness table."""

import argparse
import csv
from pathlib import Path

from diagonal_key_replay import archive_codes, contributions, rank, read_records


def archived_key(mask):
    key = 0
    for width, offset in ((1, 0), (2, 1), (4, 9)):
        for pair in range(width*width):
            chunk = (mask >> (offset+pair*width)) & ((1 << width)-1)
            key |= chunk << (offset+(width*width-1-pair)*width)
    return rank(key)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("base_records", type=Path)
    args = parser.parse_args()
    wanted = {}
    with args.table.open(encoding="ascii", newline="") as source:
        for row in csv.DictReader(source, delimiter="\t"):
            lo, hi, count = int(row["lo64"]), int(row["hi9"]), int(row["count"])
            if not 0 <= lo < 2**64 or not 0 <= hi < 2**9 or count < 1:
                raise ValueError("invalid natural short key")
            key = archived_key(lo+(hi << 64))
            if key in wanted:
                raise ValueError("duplicate short key")
            wanted[key] = count
    base = read_records(args.base_records)
    codes = archive_codes(args.archive)
    ids = {}
    for i, entry in enumerate(base):
        key = entry >> 30
        if key in wanted:
            if entry % (1 << 30) != codes[i]:
                raise ValueError("base row order disagrees with the witness archive")
            ids[key] = i
    if len(ids) != len(wanted):
        raise ValueError("a key is missing from the 4096 archive")
    counts = contributions(args.archive, set(ids.values()))
    drop = added = selected = 0
    for key, i in ids.items():
        n3,g3,n4,g4 = counts[i]
        old = 1+n3-g3+n4-g4
        if wanted[key] > old:
            selected += 1
            drop += old
            added += wanted[key]
    print(f"selected {selected}/{len(wanted)} keys; removed {drop} old states, added {added}")
    print(f"4096 census and fixed-row splice: {2216447-drop+added}")


if __name__ == "__main__":
    main()
