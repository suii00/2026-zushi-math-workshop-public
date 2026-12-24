"""Five or six pair lines and one useful triple with seventeen old points."""
import argparse
from collections import Counter
from itertools import combinations

from audit_low_usefulness import OLD, ON, RICH, bits, passes_old, population
from seven_general15 import (DELETIONS, compatible_fixed_lines, might_survive,
                              one_point_survives, pivot_profile, placements,
                              possible, possible_pivots)


def triple_pivots(dead, hard, scores):
    covers = {}
    for i, delta in scores:
        on = [j for j in ON[i] if j not in dead]
        cover = hard & bits(on[k] for k in possible(len(on), delta, 3))
        if cover:
            assert population(cover) <= 2
            covers[i] = cover
    return covers


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pairs", type=int, choices=(5, 6), default=6)
    number = parser.parse_args().pairs
    counts, shapes, old_ok, final = (Counter() for _ in range(4))
    unresolved = set()
    for dead in DELETIONS:
        hard, pair, active = pivot_profile(dead)
        triple = triple_pivots(dead, hard, active)
        size = population(hard)
        if size > 2*(number+1):
            continue
        old = tuple(p for i, p in enumerate(OLD) if i not in dead)
        scores = dict(active)
        for chosen in combinations(pair, number):
            left = hard
            for i in chosen:
                left &= ~pair[i]
            if population(left) > 2:
                continue
            for t, cover in triple.items():
                if t in chosen or left & ~cover:
                    continue
                counts[size, t in RICH] += 1
                supports = chosen+(t,)
                for fixed, free in placements(supports, (2,)*number + (3,)):
                    key = (size, t in RICH, len(free))
                    shapes[key] += 1
                    if number == 5:
                        left_fixed = hard
                        for i in chosen:
                            left_fixed &= ~possible_pivots(old, fixed, free, i, pair[i], scores[i])
                        left_fixed &= ~possible_pivots(old, fixed, free, t, cover, scores[t])
                        if left_fixed:
                            continue
                        if might_survive(old, fixed, free, active, False):
                            old_ok[key] += 1
                            if compatible_fixed_lines(old, fixed, free, supports, False):
                                final[key] += 1
                                unresolved.add(dead)
                        continue
                    assert len(free) <= 1 and None not in free
                    moving = free[0] if free else None
                    if passes_old(fixed, moving, active):
                        old_ok[key] += 1
                        if one_point_survives(old, fixed, moving, False):
                            final[key] += 1
                            print("surviving case", dead, chosen, t, fixed, moving)
    print("selected pair lines", number)
    print("covers by hard points and rich status of triple line", sorted(counts.items()))
    print("placements by hard points, rich status, and free points", sorted(shapes.items()))
    if number == 6:
        print("placements passing old lines", sorted(old_ok.items()))
        print("placements passing all determined lines", sorted(final.items()))
        assert not final
    else:
        print("placements passing pivot and fixed-line checks", sorted(old_ok.items()))
        print("placements passing joint sign constraints on fixed lines", sorted(final.items()))
        print("deletions not eliminated in five-pair and one-triple case", len(unresolved))
        assert not final


if __name__ == "__main__":
    main()
