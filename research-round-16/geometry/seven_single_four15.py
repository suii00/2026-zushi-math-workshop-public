"""A single useful four-new line supported by two published points."""
from collections import Counter
from itertools import combinations

from audit_low_usefulness import BASE, OLD, OLD_SIGNS, ON, RICH, bits, population
from seven_general15 import (DELETIONS, compatible_fixed_lines, might_survive,
                              pivot_profile, placements, possible, possible_pivots)


def main():
    counts, shapes, fixed_pass, joint_pass = (Counter() for _ in range(4))
    unresolved = set()
    for dead in DELETIONS:
        hard, pair, active = pivot_profile(dead)
        size = population(hard)
        if size > 14:
            continue
        old = tuple(p for i, p in enumerate(OLD) if i not in dead)
        axes = {}
        scores = tuple(base - sum(OLD_SIGNS[j][i] for j in dead)
                       for i, base in enumerate(BASE))
        for i, ids in enumerate(ON):
            order = [j for j in ids if j not in dead]
            if not order:
                continue
            cover = hard & bits(order[k] for k in possible(len(order), scores[i], 4))
            if cover:
                axes[i] = cover
        for number in (4, 5, 6):
            if size > 3+2*number:
                continue
            for chosen in combinations(pair, number):
                left = hard
                for i in chosen:
                    left &= ~pair[i]
                if population(left) > 3:
                    continue
                for axis, cover in axes.items():
                    rich_axis = axis in RICH
                    if axis in chosen or left & ~cover or (rich_axis and number == 6):
                        continue
                    counts[size, number, rich_axis] += 1
                    supports = chosen + (axis,)
                    for fixed, moving in placements(supports, (2,)*number + (4,)):
                        key = size, number, rich_axis, len(moving)
                        shapes[key] += 1
                        fresh_coverage = possible_pivots(old,fixed,moving,axis,cover,scores[axis])
                        for i in chosen:
                            fresh_coverage |= possible_pivots(old, fixed, moving, i, pair[i], scores[i])
                        if hard & ~fresh_coverage:
                            continue
                        if not might_survive(old, fixed, moving, active, False):
                            continue
                        fixed_pass[key] += 1
                        if compatible_fixed_lines(old, fixed, moving, supports, False):
                            joint_pass[key] += 1
                            unresolved.add(dead)
    print("cover choices by hard pivots, pair lines and rich axis", sorted(counts.items()))
    print("placements by hard pivots, pair lines, rich axis and free points", sorted(shapes.items()))
    print("placements passing pivot and separate fixed-line checks", sorted(fixed_pass.items()))
    print("placements passing joint fixed-line signs or exact one-variable checks", sorted(joint_pass.items()))
    print("deletions remaining", len(unresolved))
    assert not joint_pass


if __name__ == "__main__":
    main()
