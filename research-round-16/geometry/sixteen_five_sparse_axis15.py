"""A carrier through at most one retained point cannot support five new points."""
from collections import Counter

from audit_low_usefulness import RICH, bits, population
from sixteen_five_outer15 import deletion_orbits
from sixteen_general_bound15 import deletion_rows, pivot_masks


def roles(hard, rows):
    result = []
    for line in RICH:
        if line not in rows:
            continue
        order, score = rows[line]
        if len(order) < 3:
            continue
        local = bits(j for j, p in enumerate(order) if hard & (1 << p))
        choices = []
        for r in (1, 2):
            for mask, new in pivot_masks(len(order), local, score, r):
                covered = bits(p for j, p in enumerate(order) if mask & (1 << j))
                if r == 1:
                    assert covered == 0
                if covered or new:
                    choices.append((r == 2, covered, new))
        if choices:
            result.append(choices)
    return result


def bounds(hard, options):
    # Later options may witness any of these hard pivots. Permit one remaining
    # hard old point for the five-new carrier when pruning partial assignments.
    future = [0] * (len(options) + 1)
    for i in reversed(range(len(options))):
        future[i] = future[i + 1]
        for _, covered, _ in options[i]:
            future[i] |= covered

    states = {(0, 0): 0}
    for i, choices in enumerate(options):
        nxt = {}
        missed = hard & ~future[i + 1]
        for (used, covered), new in states.items():
            for pair, other, extra in [(0, 0, 0), *choices]:
                n = used + pair
                m = covered | other
                if n > 6 or population(missed & ~m) > 1:
                    continue
                key = (n, m)
                nxt[key] = max(nxt.get(key, -1), new + extra)
        states = nxt
    # Optimistically count the same new point on two rich lines as two.
    return max((new - population(hard & ~m) for (_, m), new in states.items()), default=-1)


def main():
    census = Counter()
    for dead in deletion_orbits():
        hard, rows = deletion_rows(dead)
        allowance = bounds(hard, roles(hard, rows))
        census[population(hard), allowance] += 1
        assert allowance < 6, (dead, hard, allowance)
    assert sum(census.values()) == 6783
    print('deletion orbits by hard count and maximum new rotations minus uncovered hard count', sorted(census.items()))


if __name__ == '__main__':
    main()
