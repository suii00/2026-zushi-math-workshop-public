"""Rule out large discrepancy for Table 3 with any number of collinear additions."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations

from audit_low_usefulness import BASE, LINES, OLD, OLD_SET, ON, RICH, cross, side
from carrier_cells15 import lines_at_events
from four_triples import primitive


@cache
def position(point):
    x, y, z = point
    return Fraction(x, z), Fraction(y, z)


def hard_pivots():
    # For both parities, only endpoints of an original five-point line can
    # witness a rotation without a new point on the line.
    free = {i for row in ON if len(row) == 5 for i in (row[0], row[-1])}
    hard = sum(1 << i for i in range(len(OLD)) if i not in free)
    assert hard.bit_count() == 15 and max(map(len, ON)) == 5
    return hard


def carrier_catalogue():
    # No further old secants are needed to test the hard pivot condition.
    events = set(OLD)
    events.update(primitive((LINES[i][1], -LINES[i][0], 0)) for i in RICH)
    events.update(
        hit for i, j in combinations(RICH, 2) if (hit := cross(LINES[i], LINES[j]))
    )
    return set(lines_at_events(events))


def can_cover(entries, needed):
    suffix = [0]
    for choices in reversed(entries):
        available = suffix[-1]
        for mask in choices.values():
            available |= mask
        suffix.append(available)
    suffix.reverse()
    if needed & ~suffix[0]:
        return "missing support"

    @cache
    def complete(start, previous, pending):
        if not pending:
            return True
        if pending & ~suffix[start]:
            return False
        for offset, mask in entries[start].items():
            if offset > previous and pending & mask:
                if complete(start + 1, offset, pending & ~mask):
                    return True
        return complete(start + 1, previous, pending)

    if complete(0, -len(OLD) - 1, needed):
        return "ordered cover"
    return "incompatible ranks"


def inspect(axis, odd_total, hard):
    threshold = 2 + odd_total
    direction = (axis[1], -axis[0], 0)
    if direction < (0, 0, 0):
        direction = tuple(-v for v in direction)
    if abs(sum(side(axis, p) for p in OLD)) < threshold:
        return "axis"
    needed = hard & ~sum(1 << j for j, p in enumerate(OLD) if not side(axis, p))
    choices = defaultdict(Counter)
    for i in RICH:
        line = LINES[i]
        point = cross(axis, line)
        if point is None or not point[2] or point in OLD_SET:
            continue
        where = position(point)
        order = ON[i]
        size = len(order)
        rank = sum(position(OLD[v]) < where for v in order)
        direction_sign = side(line, direction)
        # For u=2j-(m-1), at most size other on-line points contribute to a
        # pivot. Thus |u| <= |BASE[i]|+size <= len(OLD).
        for offset in range(-len(OLD), len(OLD) + 1):
            if offset % 2 != odd_total:
                continue
            outside = abs(BASE[i] - direction_sign * offset)
            if outside < threshold:
                continue
            mask = 0
            for j, v in enumerate(order):
                along = abs(2 * (j + (j >= rank)) - size)
                if along >= outside + (1 - odd_total):
                    mask |= 1 << v
            if mask & needed:
                choices[where][offset] |= mask & needed
    return can_cover([choices[p] for p in sorted(choices)], needed)


def main():
    hard = hard_pivots()
    axes = carrier_catalogue()
    print(
        "hard original pivots", hard.bit_count(), "carrier representatives", len(axes)
    )
    for odd in (0, 1):
        counts = Counter(inspect(axis, odd, hard) for axis in axes)
        assert counts["ordered cover"] == 0
        print(
            "total parity", odd, "hypothetical minimum", 2 + odd, sorted(counts.items())
        )


if __name__ == "__main__":
    main()
