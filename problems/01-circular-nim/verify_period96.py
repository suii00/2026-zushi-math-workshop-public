#!/usr/bin/env python3
"""Verify the two-unused-value proof in period-96-short-note.md."""

from itertools import islice

from auxiliary_nim import grundy_columns


LEFT = 24
BLOCK = 32
START = 480
EARLY_RULES = (
    (8, 17, 23, ((19, 12), (21, 14))),
    (10, 19, 33, ((21, 12), (23, 14))),
    (12, 21, 35, ((23, 12), (33, 22))),
    (14, 23, 37, ((33, 20), (35, 22))),
)
LATE_RULES = tuple(
    rule
    for r in range(16, BLOCK, 4)
    for rule in (
        (r, r + 19, r + 23, ((r + 17, 18), (r + 21, 22))),
        (r + 2, r + 17, r + 25, ((r + 21, 20), (r + 23, 22))),
    )
)


def verify_forbidden_values(columns):
    """Check the lower-row period and the exclusions used by the proof."""
    # For rows 0..23, the 46-column window and its phase determine the future.
    for c in range(447, 493):
        for b in range(LEFT):
            assert columns[c + BLOCK][b] == columns[c][b] + BLOCK, (c, b)

    forbidden = []
    for r in range(BLOCK):
        smaller_rows = columns[START + r][:LEFT]
        for i in range(1, LEFT, 2):
            assert smaller_rows[i] == START + r + i + 1, (r, i)
        forbidden.append(
            {i ^ r for i in range(LEFT + 1)}
            | {LEFT ^ j for j in range(r + 1)}
            | {value - START for value in smaller_rows}
        )

    for r, target, common, witnesses in EARLY_RULES + LATE_RULES:
        assert {target, common}.isdisjoint(forbidden[r]), (r, target, common)
        for value, row in witnesses:
            assert columns[START + r][row] == START + value, (r, value, row)
    return forbidden


def verify_block_cycle(columns, forbidden):
    """Run the two-value rule and compare it with full legal-move mex."""
    cycle = (17, 21, 19)
    band = set(range(1 - LEFT, LEFT + 1))
    for index, initial in enumerate((*cycle, cycle[0])):
        boundary = START + index * BLOCK
        prior_values = {column[LEFT] - boundary for column in columns[:boundary]}
        assert band - prior_values == {initial, 23}, boundary

    gates = {rule[0]: rule[1:] for rule in EARLY_RULES + LATE_RULES}
    for index, initial in enumerate(cycle):
        boundary = START + index * BLOCK
        carried, common = initial, 23
        for r in range(BLOCK):
            fresh = LEFT + 1 + r
            choices = {carried, common, fresh} - forbidden[r]
            if r in gates:
                target, expected_common, witnesses = gates[r]
                assert common == expected_common
                assert carried in {target, *(value for value, _ in witnesses)}
                chosen = target if carried == target else common
                if carried == target:
                    carried = common
                common = fresh
            else:
                chosen = fresh
            assert min(choices) == chosen, (initial, r, choices, chosen)
            assert columns[boundary + r][LEFT] == boundary + chosen, (boundary, r)
        assert common - BLOCK == 23
        assert carried - BLOCK == cycle[(index + 1) % len(cycle)]
        print(f"Boundary {boundary}: {{{initial}, 23}} -> {{{carried - BLOCK}, 23}}")


def verify_minimality(columns):
    """Join the finite prefix and check the three exceptional comparisons."""
    for c in range(410, START):
        assert columns[c + 96][LEFT] == columns[c][LEFT] + 96, c

    for c, shift, expected in (
        (409, 96, (19, 25)),
        (412, 32, (23, 19)),
        (410, 48, (23, 9)),
    ):
        offsets = columns[c][LEFT] - c, columns[c + shift][LEFT] - c - shift
        assert offsets == expected, (c, shift, offsets)
        print(f"c={c}, shift={shift}: offsets {offsets[0]} and {offsets[1]}")


def main():
    columns = list(islice(grundy_columns(LEFT), START + 3 * BLOCK))
    forbidden = verify_forbidden_values(columns)
    verify_block_cycle(columns, forbidden)
    verify_minimality(columns)
    print("Verified: least additive period 96, earliest start 410.")


if __name__ == "__main__":
    main()
