"""Old-supported four-new and triple lines, with their accompanying pair lines."""
import argparse
from collections import Counter
from itertools import combinations

from audit_low_usefulness import BASE, LINES, OLD, OLD_SIGNS, ON, RICH, bits, meet, population
from seven_general15 import (DELETIONS, compatible_fixed_lines, might_survive,
                              pivot_profile, placements, possible, possible_pivots)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choices = parser.add_mutually_exclusive_group()
    choices.add_argument("--one-short", action="store_true",
                         help="exactly one high support is not rich; require a shared fresh point")
    choices.add_argument("--both-short", action="store_true",
                         help="neither high support is rich; require a shared fresh point")
    args = parser.parse_args()
    short_count = 2 if args.both_short else int(args.one_short)
    covers, shapes, preliminary, unresolved = (Counter() for _ in range(4))
    for dead in DELETIONS:
        hard, pair, active = pivot_profile(dead)
        size = population(hard)
        if size > (14 if short_count == 2 else 13):
            continue
        scores = tuple(d-sum(OLD_SIGNS[j][i] for j in dead) for i,d in enumerate(BASE))
        old = tuple(p for i,p in enumerate(OLD) if i not in dead)
        axes = [{}, {}]
        for i in range(len(LINES)) if short_count else RICH:
            if short_count == 2 and i in RICH:
                continue
            kept = [j for j in ON[i] if j not in dead]
            if not kept:
                continue
            for j,r in enumerate((4,3)):
                if r == 3 and len(kept) < 2:
                    continue
                mask = hard & bits(kept[k] for k in possible(len(kept),scores[i],r))
                if mask:
                    axes[j][i] = mask
        for n in ((4,5) if short_count == 2 else (3,4)):
            if size > 2*n+(4 if short_count==2 else 5):
                continue
            for chosen in combinations(pair,n):
                left = hard
                for i in chosen:
                    left &= ~pair[i]
                if population(left)>5:
                    continue
                for primary,pivots in axes[0].items():
                    if primary in chosen:
                        continue
                    todo = left & ~pivots
                    if population(todo) > 2:
                        continue
                    for triple,more_pivots in axes[1].items():
                        if primary==triple or triple in chosen or todo & ~more_pivots:
                            continue
                        if short_count:
                            if short_count == 1 and (primary in RICH) == (triple in RICH):
                                continue
                            join = meet(LINES[primary],LINES[triple])
                            if join is None:
                                continue
                        covers[size,n] += 1
                        supports = chosen+(primary,triple)
                        mandatory = (join,) if short_count else ()
                        for fixed,moving in placements(supports,(2,)*n+(4,3),mandatory):
                            if short_count == 2:
                                assert len(moving) <= (3 if n==4 else 1)
                            else:
                                assert len(moving) <= (2 if n==3 else 0)+short_count
                            key = size,n,len(moving)
                            shapes[key] += 1
                            actual = possible_pivots(old,fixed,moving,primary,pivots,scores[primary])
                            actual |= possible_pivots(old,fixed,moving,triple,more_pivots,scores[triple])
                            for i in chosen:
                                actual |= possible_pivots(old,fixed,moving,i,pair[i],scores[i])
                            if hard & ~actual or not might_survive(old,fixed,moving,active,False):
                                continue
                            preliminary[key] += 1
                            if compatible_fixed_lines(old,fixed,moving,supports,False):
                                unresolved[key] += 1
                                print("unresolved",dead,supports,fixed,moving,flush=True)
    print("number of nonrich high supports",short_count)
    print("four-and-triple cover choices",sorted(covers.items()))
    print("templates by hard pivots, pair lines and movable points",sorted(shapes.items()))
    print("passing pivot and fixed-line bounds",sorted(preliminary.items()))
    print("unresolved",sorted(unresolved.items()))


if __name__ == "__main__":
    main()
