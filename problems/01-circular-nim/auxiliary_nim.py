#!/usr/bin/env python3
"""Certify the additive period of three-pile Auxiliary Nim with center 1."""

import argparse
from itertools import count


def grundy_columns(max_left):
    """Yield g_b(c) for 0 <= b <= max_left, in order of increasing c."""
    earlier_options = [set() for _ in range(max_left + 1)]
    for right in count():
        column = []
        for left in range(max_left + 1):
            # At fixed right: reduce the left pile, the center, or both.
            same_column_options = set(column)
            same_column_options.update(reduced ^ right for reduced in range(left + 1))

            # Earlier columns supply exactly the options that reduce the right pile.
            value = 0
            while value in same_column_options or value in earlier_options[left]:
                value += 1
            column.append(value)
            earlier_options[left].update((value, left ^ right))
        yield column


def period_certificate(left):
    """Return the starts of matching windows and the computed offsets g_b(c)-c."""
    modulus = 1 << left.bit_length()
    width = max(1, 2 * left)
    columns = grundy_columns(left)
    offsets = []
    seen = {}
    for right in count():
        start = right - width
        if start >= 0:
            # The proof in notes.md shows that this state determines
            # all subsequent columns of offsets.
            state = (right % modulus, tuple(offsets[start:right]))
            if state in seen:
                return seen[state], start, [column[left] for column in offsets]
            seen[state] = start
        offsets.append(tuple(value - right for value in next(columns)))


def minimal_period(offsets, first, second):
    """Return the least eventual period and its earliest starting index."""
    cycle = offsets[first:second]
    width = len(cycle)
    period = next(
        shift
        for shift in range(1, width + 1)
        if width % shift == 0 and cycle == cycle[shift:] + cycle[:shift]
    )
    last_failure = max(
        (right for right in range(first) if offsets[right] != offsets[right + period]),
        default=-1,
    )
    return period, last_failure + 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left", type=int, help="number of stones in the fixed endpoint")
    args = parser.parse_args()
    if args.left < 0:
        parser.error("left must be nonnegative")

    first, second, offsets = period_certificate(args.left)
    period, start = minimal_period(offsets, first, second)
    width = max(1, 2 * args.left)
    print(f"Matching windows: {first}..{first + width - 1}, {second}..{second + width - 1}")
    print(f"Least additive period: {period}")
    print(f"Earliest start: {start}")
    print(f"Offsets g_{args.left}(c)-c for c={start}..{start + period - 1}:")
    for index in range(start, start + period, 16):
        chunk = offsets[index:min(index + 16, start + period)]
        print(f"{index}: {' '.join(map(str, chunk))}")


if __name__ == "__main__":
    main()
