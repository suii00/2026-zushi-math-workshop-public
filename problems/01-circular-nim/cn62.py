#!/usr/bin/env python3
"""Circular Nim CN(6,2): P/N-position enumerator.

Rules (see notes.md):
  - position x = (x_1, ..., x_6), x_i >= 0, indices mod 6
  - a move picks adjacent piles i, i+1 and decreases only those two,
    at least one strictly; other piles unchanged
  - player who cannot move loses (normal play)

A position is P if it is terminal or every move leads to an N-position;
it is N if some move leads to a P-position.

Usage:
  python3 cn62.py [max_total]
Prints, for each total 0..max_total, the number of positions, the number
of P-positions, and how many P-positions lie outside the symmetric family
(a, b, c, a, b, c). Also self-checks the symmetric family and the
two-stone conjecture stated in notes.md.
"""

from functools import lru_cache
from itertools import combinations_with_replacement
import sys

N_PILES = 6


def moves(x):
    """Yield all positions reachable from x in one move."""
    for i in range(N_PILES):
        j = (i + 1) % N_PILES
        for a in range(x[i] + 1):
            for b in range(x[j] + 1):
                if a == x[i] and b == x[j]:
                    continue
                y = list(x)
                y[i] = a
                y[j] = b
                yield tuple(y)


@lru_cache(maxsize=None)
def is_p(x):
    """True iff x is a P-position."""
    return all(not is_p(y) for y in moves(x))


def positions_with_total(total):
    """Yield all positions (tuples of length N_PILES) with the given sum."""
    yield from _compositions(total, N_PILES)


def _compositions(total, k):
    if k == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in _compositions(total - first, k - 1):
            yield (first,) + rest


def is_symmetric(x):
    return x[0] == x[3] and x[1] == x[4] and x[2] == x[5]


def main():
    max_total = int(sys.argv[1]) if len(sys.argv) > 1 else 4

    print(f"Circular Nim CN(6,2): totals 0..{max_total}")
    for total in range(max_total + 1):
        positions = list(positions_with_total(total))
        p_positions = [x for x in positions if is_p(x)]
        outside = [x for x in p_positions if not is_symmetric(x)]
        print(
            f"total={total}: positions={len(positions)}, "
            f"P={len(p_positions)}, P outside symmetric family={len(outside)}"
        )
        if total <= 2:
            for x in sorted(p_positions):
                print(f"    P: {x}")

    # Self-check 1: the symmetric family (a,b,c,a,b,c) must all be P.
    bad = []
    for a, b, c in combinations_with_replacement(range(5), 3):
        x = (a, b, c, a, b, c)
        if sum(x) <= max_total and not is_p(x):
            bad.append(x)
    print(f"symmetric-family check (total <= {max_total}): "
          f"{'OK' if not bad else 'FAILED: ' + str(bad)}")

    # Self-check 2: two-stone conjecture (distinct piles):
    # P iff the two piles are non-adjacent on the 6-cycle.
    conj_ok = True
    for i in range(N_PILES):
        for j in range(N_PILES):
            if i == j:
                continue
            x = [0] * N_PILES
            x[i] += 1
            x[j] += 1
            x = tuple(x)
            adjacent = (j - i) % N_PILES in (1, N_PILES - 1)
            if is_p(x) == adjacent:  # P must coincide with non-adjacent
                conj_ok = False
                print(f"conjecture counterexample: {x}")
    print(f"two-stone conjecture check: {'OK' if conj_ok else 'FAILED'}")


if __name__ == "__main__":
    main()
