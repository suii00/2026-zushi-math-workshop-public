"""Replay the three permanent short keys and their archived witness contributions."""

import argparse
import gzip
from itertools import permutations
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"short10"))
from archive_base import COUNT, archive_codes, rank, read_records


def fixed_rows(path, maximum):
    rows = []
    with path.open("rb") as source:
        if source.read(8) != b"PASSRBIN":
            raise ValueError("wrong fixed-row archive header")
        for a in range(maximum+1):
            row, start, period = struct.unpack("<III", source.read(12))
            if row != a or not period:
                raise ValueError("missing fixed row")
            offsets = struct.unpack(f"<{start+period}h", source.read(2*(start+period)))
            rows.append((start, period, offsets))
    return rows


def short_keys(rows, head):
    natural, archived = 0, 0
    axis = head.index(min(head))
    first, second = (axis+1)%3, (axis+2)%3
    for width, offset in ((1, 0), (2, 1), (4, 9)):
        for x in range(width):
            for y in range(width):
                for w in range(width):
                    lo = (x, y, w)
                    a = width*head[axis]+lo[axis]
                    start, period, row = rows[a]
                    b = width*head[first]+lo[first]
                    c = width*head[second]+lo[second]
                    position = b if b < start else start+(b-start)%period
                    if row[position] != c-b:
                        continue
                    natural |= 1 << (offset+(x*width+y)*width+w)
                    archived |= 1 << (offset+(width*width-1-x*width-y)*width+w)
    return natural, rank(archived)


def diagonal(z, axis):
    return tuple(0 if i == axis else z for i in range(3))


def contributions(path, owner_ids):
    new = {owner: [0, 0, 0, 0] for owner in owner_ids}
    parents = []
    with gzip.open(path, "rb") as source:
        header = struct.unpack("<IIII", source.read(16))
        if header != (0x34303936, COUNT, 58688, 12120):
            raise ValueError("unexpected old history header")
        source.seek(16+4*COUNT)
        for _ in range(header[2]):
            owner, count = struct.unpack("<II", source.read(8))
            parents.extend([owner]*count)
            if owner in new:
                new[owner][0] += count
                new[owner][1] += 1
            source.read(4*count)
        for _ in range(header[3]):
            parent, count = struct.unpack("<II", source.read(8))
            owner = parent if parent < COUNT else parents[parent-COUNT]
            if owner in new:
                new[owner][2] += count
                new[owner][3] += 1
            source.read(4*count)
        if source.read(1):
            raise ValueError("extra archive bytes")
    return new


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("base_records", type=Path)
    parser.add_argument("--dfa-states", type=int, default=203087)
    parser.add_argument("--adjacent-count", nargs=2, type=int, metavar=("EVEN", "ODD"))
    parser.add_argument("--high-one-counts", nargs=4, type=int, metavar=("EQUAL_EVEN", "EQUAL_ODD", "ADJACENT_EVEN", "ADJACENT_ODD"))
    args = parser.parse_args()
    if args.dfa_states < 3:
        parser.error("the tested interval must include the three small prefixes")
    if args.adjacent_count and min(args.adjacent_count) <= 0:
        parser.error("adjacent state counts must be positive")
    if args.high_one_counts and min(args.high_one_counts) <= 0:
        parser.error("high-one state counts must be positive")
    rows = fixed_rows(args.rows, 7 if args.high_one_counts else 3)
    for width in (2, 4):
        for start, period, _ in rows[:width]:
            if 3*width < start or width % period:
                raise ValueError("block does not yet have a permanent key")
    start, period, d = rows[0]
    if start > 3 or any(d[start+i] == 0 for i in range(period)):
        raise ValueError("zero-length reply is not constant")
    shared = [short_keys(rows, diagonal(3, arm)) for arm in range(3)]
    replacement_counts = [args.dfa_states-3]*3
    for z in range(3):
        masks = [short_keys(rows,diagonal(z,arm)) for arm in range(3)]
        print(f"z={z} natural masks:", [format(mask,"019x") for mask, _ in masks])
        if any(mask == shared[arm] for arm, mask in enumerate(masks)):
            raise ValueError("one of the omitted small prefixes has the permanent key")
    if args.adjacent_count:
        if 2 % period:
            raise ValueError("zero-length reply is not constant within each parity")
        for parity, z in enumerate((4, 3)):
            neighbors = [short_keys(rows, head) for head in permutations((0,z,z+1))]
            shared.extend(neighbors)
            replacement_counts.extend([args.adjacent_count[parity]]*len(neighbors))
    if args.high_one_counts:
        for width in (1, 2, 4):
            for start, period, _ in rows[width:2*width]:
                if 8*width < start or (2*width) % period:
                    raise ValueError("a high-one parity key has not stabilized")
        for gap in (0, 1):
            for parity, z in enumerate((8, 9)):
                heads = sorted(set(permutations((1,z,z+gap))))
                shared.extend(short_keys(rows,head) for head in heads)
                replacement_counts.extend([args.high_one_counts[2*gap+parity]]*len(heads))
    if len(set(shared)) != len(shared):
        raise ValueError("the selected orientations would not be disjoint")

    old = read_records(args.base_records)
    codes = archive_codes(args.archive)
    wanted = {key: arm for arm, (_,key) in enumerate(shared)}
    owner_ids = [None]*len(shared)
    for i, entry in enumerate(old):
        number = entry >> 30
        if number in wanted:
            if entry % (1 << 30) != codes[i]:
                raise ValueError("old row order disagrees with the archive")
            owner_ids[wanted[number]] = i
    if any(owner is None for owner in owner_ids):
        raise ValueError("missing shared key in the archived base")
    stats = contributions(args.archive, owner_ids)
    total = 0
    for arm, owner in enumerate(owner_ids):
        n3,g3,n4,g4 = stats[owner]
        count = 1+n3-g3+n4-g4
        print(f"arm {arm}: natural {shared[arm][0]:019x}, archive row {owner}, "
              f"layers ({n3}, {g3}, {n4}, {g4}), contribution {count}, "
              f"replacement {replacement_counts[arm]}")
        total += count
    added = sum(replacement_counts)
    print(f"remove {total}, add {added}; new 4096-based bound {2216447-total+added}")


if __name__ == "__main__":
    main()
