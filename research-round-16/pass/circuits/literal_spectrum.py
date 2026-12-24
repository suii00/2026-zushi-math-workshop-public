"""Find all Hamming moduli obtainable by one literal projection to each fixed pass row."""

import argparse
from collections import defaultdict
from math import lcm
from pathlib import Path

from check_projection import load_rows


def odd_part(value):
    while value % 2 == 0:
        value //= 2
    return value


def spectrum(row):
    period = row.period
    odd = odd_part(period)
    word = [row.delta(row.first + (j - row.first) % period) for j in range(period)]
    result = {}
    for length in range(1, odd + 1):
        if odd % length:
            continue
        step = period // length
        for r in range(step):
            classes = defaultdict(list)
            for j in range(length):
                classes[word[r + step * j]].append(j)
            for t, indices in classes.items():
                if length % len(indices):
                    continue
                modulus = length // len(indices)
                start = indices[0]
                if all((j - start) % modulus == 0 for j in indices):
                    result.setdefault(modulus, ((r + step * start) % period, step, t))
    # The progression is in the periodic region; verify each equality for one
    # entire orbit (not just the points that are accepted).
    for m, (a, s, t) in result.items():
        assert all(
            (word[(a + s * j) % period] == t) == (j % m == 0) for j in range(odd)
        )
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--highest", type=int, default=37)
    args = parser.parse_args()
    rows = load_rows(args.archive, args.highest)
    first_single = {}
    first_finite = {}
    common = 1
    for a, row in enumerate(rows):
        witnesses = spectrum(row)
        print("row", a, "period", row.period, "one-query moduli", sorted(witnesses))
        for m, data in sorted(witnesses.items()):
            first_single.setdefault(m, (a, *data))
        common = lcm(common, odd_part(row.period))
        for m in range(1, common + 1):
            if common % m == 0:
                first_finite.setdefault(m, a)
    print(
        "modulus; first row bound for finitely many queries; first row for one query; (start,step,offset)"
    )
    for m in sorted(first_finite):
        print(m, first_finite[m], first_single.get(m))
    if len(rows) > 9:
        row = rows[9]
        print("row 9 absolute even/odd fibres")
        for r in (0, 1):
            print(
                r,
                [row.delta(row.first + (r + 2 * j - row.first) % 10) for j in range(5)],
            )


if __name__ == "__main__":
    main()
