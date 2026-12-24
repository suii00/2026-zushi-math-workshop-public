"""Nine additions with one selected original-rich and one original-thin triple."""

import argparse
from collections import Counter

from audit_low_usefulness import LINES, OLD, population
from fifteen_general15 import deletions, first_old_lines, retained_rows
from fifteen_one_triple15 import (
    accounts, excludes, origin_hard, original_rows, rich_options, support_vectors,
    thin_options,
)
from fifteen_two_thin_triples15 import geometries
from sixteen_general_bound15 import CENTRAL, before_origin


def cases(dead):
    ordinary, _, full = retained_rows(dead)
    rows = original_rows(dead)
    for origin in (False, True):
        if origin and not any(len(rows[i][0]) == 2 and
                              len({before_origin(p) for p in rows[i][0]}) == 1 for i in CENTRAL):
            continue
        hard = origin_hard(rows, dead) if origin else ordinary
        if population(hard)+9 > 19+2*full+2*origin:
            continue
        external = tuple(thin_options(rows, hard))
        if not external:
            continue
        rich = tuple(rich_options(rows, hard, origin, True))
        good = accounts(rich, external, hard, origin, cap=16+origin, count_triple=1)
        if good:
            yield origin, hard, full, rich, external, good


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deletions", nargs=2, type=int, default=(1,18102), metavar=("FIRST", "LAST"))
    parser.add_argument("--census", action="store_true")
    args = parser.parse_args()
    if not 1 <= args.deletions[0] <= args.deletions[1] <= 18102:
        parser.error("deletion interval outside the catalogue")
    incidence, tests = Counter(), Counter()
    unresolved = set()
    for index, dead in enumerate(deletions(), 1):
        if not args.deletions[0] <= index <= args.deletions[1]:
            continue
        for origin, hard, full, rich, external, good in cases(dead):
            for used in good:
                incidence[origin, population(hard), full, used] += 1
            if args.census:
                continue
            old = tuple(p for i, p in enumerate(OLD) if i not in dead)
            for support in support_vectors(rich, external, hard, origin, good, need_triples=1):
                tests["supports", origin] += 1
                ray = next(LINES[i] for i, r in support if r == 3)
                for shared in (False, True):
                    for fixed, moving in geometries(support, shared, origin):
                        free = len(moving)
                        tests["layouts", origin, shared, free] += 1
                        if not first_old_lines(dead, fixed, free):
                            continue
                        tests["old determinant survivors", origin, shared, free] += 1
                        if free <= 2 and excludes(old, fixed, moving, ray, incidental=True):
                            continue
                        if not unresolved:
                            print("first open layout", dead, support, shared, fixed, moving, flush=True)
                        unresolved.add((dead, support, shared, fixed, moving))
        if index % 1000 == 0:
            print(index, "profiles", len(incidence), "unresolved", len(unresolved), flush=True)
    print("mixed-triple incidence profiles", sorted(incidence.items()))
    print("tested", sorted(tests.items(), key=str))
    print("unresolved", len(unresolved))
    for record in sorted(unresolved)[:20]:
        print(record)
    assert not unresolved


if __name__ == "__main__":
    main()
