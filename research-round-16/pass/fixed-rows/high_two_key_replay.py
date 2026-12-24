"""Group exact fixed-width row-profile counts by natural short reply key."""

import argparse
from itertools import permutations
from math import gcd, lcm
from pathlib import Path

from diagonal_key_replay import archive_codes, contributions, diagonal, fixed_rows, read_records, short_keys


def short_period(rows, high, first_z):
    periods = []
    for width in (1, 2, 4):
        for a in range(high*width, (high+1)*width):
            start, period, _ = rows[a]
            if first_z*width < start:
                raise ValueError("a short response has not reached its periodic part")
            periods.append(period//gcd(period, width))
    return lcm(*periods)


def excluded(rows):
    used = [short_keys(rows, diagonal(3, arm)) for arm in range(3)]
    for z in (3, 4):
        used.extend(short_keys(rows, head) for head in permutations((0,z,z+1)))
    for gap in (0, 1):
        for z in (8, 9):
            heads = set(permutations((1,z,z+gap)))
            used.extend(short_keys(rows, head) for head in heads)
    if len(set(used)) != 33:
        raise ValueError("the existing short keys must be pairwise distinct")
    return set(used)


def masks(path, period, high):
    hist = {}
    with path.open(encoding="ascii") as source:
        for line in source:
            if line.startswith("mask "):
                _, gap, mask, count = line.split()
                gap, mask, count = int(gap), int(mask), int(count)
                if not 0 <= gap <= high+1 or not 0 < mask < 1 << period or count <= 0:
                    raise ValueError("invalid color residue histogram")
                row = hist.setdefault(gap, {})
                if mask in row:
                    raise ValueError("duplicate color residue mask")
                row[mask] = count
    if not {0, 1}.issubset(hist):
        raise ValueError("missing color residue histogram")
    return hist


def admissible(rows, period, hist, high, first_z):
    used = excluded(rows) if high == 2 else set()
    output = {}
    for gap in sorted(hist):
        for order in permutations(range(3)):
            reply_masks = {}
            for residue in range(period):
                z = first_z+(residue-first_z)%period
                labels = (high,z,z+gap)
                key = short_keys(rows, tuple(labels[i] for i in order))
                if key not in used:
                    reply_masks[key] = reply_masks.get(key,0) | (1 << residue)
            for key, active in reply_masks.items():
                supplied = sum(n for occurrence, n in hist[gap].items() if occurrence & active)
                if supplied > output.get(key,(0,0))[0]:
                    output[key] = (supplied,gap)
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path)
    parser.add_argument("histogram", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("base_records", type=Path)
    parser.add_argument("--high-minimum", type=int, choices=(2, 3), default=2)
    args = parser.parse_args()
    high = args.high_minimum
    first_z = 128 if high == 2 else 256
    rows = fixed_rows(args.rows, 4*(high+1)-1)
    period = short_period(rows, high, first_z)
    if period != 40:
        raise ValueError("unexpected short residue period")
    keys = admissible(rows,period,masks(args.histogram,period,high),high,first_z)
    wanted = {archived: natural for natural, archived in keys}
    ids = {}
    base = read_records(args.base_records)
    codes = archive_codes(args.archive)
    for i, entry in enumerate(base):
        key = entry >> 30
        if key in wanted:
            if codes[i] != entry % (1 << 30):
                raise ValueError("base row order disagreement")
            ids[key] = i
    if len(ids) != len(keys):
        raise ValueError("one or more shared keys are missing from the archived base")
    old = contributions(args.archive, set(ids.values()))
    gain, selected = 0, 0
    print("natural_key replacement 4096_archived_contribution family")
    for (natural, archived), (count,gap) in sorted(keys.items()):
        n3,g3,n4,g4 = old[ids[archived]]
        was = 1+n3-g3+n4-g4
        source = "rows64-76" if high == 2 else "rows48-63"
        print(f"{natural:019x} {count} {was} min{high}-gap{gap}-{source}")
        if count > was:
            gain += count-was
            selected += 1
    print(f"{len(keys)} new permanent keys; {selected} improve the 4096 census; add {gain} net states")
    if high == 2:
        print(f"combined 4096-based bound {15896711+gain}")


if __name__ == "__main__":
    main()
