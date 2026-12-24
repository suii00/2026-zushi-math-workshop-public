"""Nine additions with two selected original-thin triple lines."""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product

from audit_low_usefulness import LINES, OLD, RICH, meet, population, side
from fifteen_general15 import crossing, deletions, first_old_lines, retained_rows
from fifteen_one_triple15 import (
    THIN, accounts, exact_triple, excludes, original_rows, rich_options,
    support_vectors, thin_hub, thin_options,
)
from sixteen_disjoint_short_four15 import pair_positions
from sixteen_general_bound15 import ORIGIN


def through_rich(point):
    return sum(not side(LINES[i], point) for i in RICH)


def joint_inventory():
    shared = Counter()
    for i, j in combinations(sorted(THIN), 2):
        joint = crossing(i, j)
        if joint is None:
            continue
        assert through_rich(joint) <= 1
        hubs = {p for p in (thin_hub(i), thin_hub(j)) if p is not None}
        rich = through_rich(joint)
        assert len(hubs) + rich <= 2
        shared[len(hubs), rich] += 1
    return shared


def double_options(rows, hard):
    base = tuple(thin_options(rows, hard))
    for (i, left), (j, right) in combinations(base, 2):
        options = {(mask | other, fresh + new)
                   for (mask, fresh), (other, new) in product(left, right)}
        yield (i, j), tuple(sorted(options))


@lru_cache(maxsize=8192)
def geometries(support, use_shared, origin=False):
    """Fix any degree-three points, and then place paired incidences."""
    rays = tuple(i for i, r in support if r == 3)
    joint = meet(*(LINES[i] for i in rays))
    if use_shared and (joint is None or joint == ORIGIN and not origin):
        return ()
    if not use_shared and joint == ORIGIN and origin:
        return ()
    hubs = tuple(sorted({p for i in rays if i in THIN and
                         (p := thin_hub(i)) is not None and p != joint}))
    blocked = frozenset((joint, *hubs))
    initial = set((ORIGIN,)) if origin else set()
    if use_shared:
        initial.add(joint)
    result = set()
    for n in range(len(hubs) + 1):
        for selected in combinations(hubs, n):
            fixed = (*sorted(initial), *selected)
            residual = [(i, r-sum(not side(LINES[i], p) for p in fixed)) for i, r in support]
            if any(r < 0 for _, r in residual):
                continue
            free = 2*(9-len(fixed))-sum(r for _, r in residual)
            if free < 0:
                continue
            axes = tuple(i for i, r in residual if r)
            for moving in combinations_with_replacement(axes, free):
                placed = [(i, r-moving.count(i)) for i, r in residual]
                if any(r < 0 for _, r in placed):
                    continue
                demand = tuple((i, r) for i, r in placed if r)
                for pair in pair_positions(demand, blocked, crossing):
                    fresh = (*fixed, *pair)
                    assert len(fresh)+free == 9
                    if all(exact_triple(fresh, LINES[i], incidental=True) for i in rays):
                        result.add((tuple(sorted(fresh)), moving))
    return tuple(sorted(result))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deletions", nargs=2, type=int, default=(1,18102), metavar=("FIRST", "LAST"))
    parser.add_argument("--census", action="store_true")
    args = parser.parse_args()
    if not 1 <= args.deletions[0] <= args.deletions[1] <= 18102:
        parser.error("deletion interval outside the catalogue")
    print("external thin intersections by available hubs and rich incidence", sorted(joint_inventory().items()))
    incidence, tests = Counter(), Counter()
    unresolved = set()
    for index, dead in enumerate(deletions(), 1):
        if not args.deletions[0] <= index <= args.deletions[1]:
            continue
        hard, _, full = retained_rows(dead)
        if population(hard)+9 > 18+2*full:
            continue
        rows = original_rows(dead)
        rich = tuple(rich_options(rows, hard, False, False))
        external = tuple(double_options(rows, hard))
        if not external:
            continue
        # The arithmetic census does not need the identities of the two axes.
        roles = {(m, n) for _, options in external for m, n in options}
        allowed = accounts(rich, ((None, roles),), hard, False, cap=14)
        for used in allowed:
            incidence[population(hard), full, used] += 1
        if allowed and not args.census:
            old = tuple(p for i, p in enumerate(OLD) if i not in dead)
            for support in support_vectors(rich, external, hard, False, allowed):
                tests["supports"] += 1
                ray = next(LINES[i] for i, r in support if r == 3)
                for shared in (False, True):
                    for fixed, moving in geometries(support, shared):
                        free = len(moving)
                        tests["layouts", shared, free] += 1
                        if not first_old_lines(dead, fixed, free):
                            continue
                        tests["old determinant survivors", shared, free] += 1
                        if free <= 2 and excludes(old, fixed, moving, ray, incidental=True):
                            continue
                        if not unresolved:
                            print("first open layout", dead, support, shared, fixed, moving, flush=True)
                        unresolved.add((dead, support, shared, fixed, moving))
        if index % 1000 == 0:
            print(index, "profiles", len(incidence), "unresolved", len(unresolved), flush=True)
    print("two-thin incidence profiles", sorted(incidence.items()))
    print("tested", sorted(tests.items(), key=str))
    print("unresolved", len(unresolved))
    for record in sorted(unresolved)[:20]:
        print(record)
    assert not unresolved


if __name__ == "__main__":
    main()
