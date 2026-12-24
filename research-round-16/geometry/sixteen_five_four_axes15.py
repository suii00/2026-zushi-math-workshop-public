"""Check five-plus-four shared axes for eight new points with sixteen retained."""

import argparse
from collections import Counter
from itertools import permutations, product

from audit_low_usefulness import LINES, OLD, ON, RICH, bits, meet, population, side
from collinear_insert15 import insert
from seven_general15 import compatible_fixed_lines, might_survive, possible_pivots
from sixteen_general_bound15 import deletion_rows, pivot_masks
from sixteen_slim_minimum15 import deletion_orbits


def placements(first, second):
    center = meet(LINES[first], LINES[second])
    if center is None:
        return None
    rows = []
    for i in RICH:
        p = meet(LINES[first], LINES[i])
        q = meet(LINES[second], LINES[i])
        if p is not None and q is not None and p != center and q != center:
            assert p != q
            rows.append((i, p, q))
    return center, rows


def masks(order, score, hard, new):
    relevant = bits(j for j, i in enumerate(order) if hard & (1 << i))
    if not relevant:
        return (0,)
    results = {bits(i for j, i in enumerate(order) if m & (1 << j))
               for m, _ in pivot_masks(len(order), relevant, score, new)}
    return tuple(m for m in sorted(results) if not any(m != n and not m & ~n for n in results))


def union(items):
    result = 0
    for item in items:
        result |= item
    return result


def selected_covers(needed, options):
    """Choose enough potential transversal pivots, respecting the endpoint budgets."""
    at_pivot = {i: tuple(j for j, (_, _, _, m) in enumerate(options) if m & (1 << i))
                for i in range(len(OLD)) if needed & (1 << i)}
    if any(not lines for lines in at_pivot.values()):
        return

    def visit(remaining, first, second, chosen):
        if not remaining:
            yield chosen, first, second
            return
        pivot = min((i for i in at_pivot if remaining & (1 << i)),
                    key=lambda i: len(at_pivot[i]))
        for j in at_pivot[pivot]:
            i, p, q, m = options[j]
            new_first, new_second = first | {p}, second | {q}
            if len(new_first) <= 4 and len(new_second) <= 3:
                yield from visit(remaining & ~m, new_first, new_second, chosen | {i})

    yield from visit(needed, frozenset(), frozenset(), frozenset())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rich-only", action="store_true",
                        help="restrict both axes to original lines with at least three old points")
    args = parser.parse_args()
    indices = RICH if args.rich_only else range(len(LINES))
    geometry = {(i, j): template for i, j in permutations(indices, 2)
                if (template := placements(i, j)) is not None}
    geometric_cover = {axis: bits(ON[axis]) for axis in indices}
    counts, deletion_counts = Counter(), Counter()
    unresolved = set()
    print("ordered geometric axis pairs", len(geometry), flush=True)
    for dead in deletion_orbits():
        hard, rows = deletion_rows(dead)
        deletion_counts[population(hard)] += 1
        pairs = {i: cover for i in RICH if i in rows
                 if (cover := union(masks(*rows[i], hard, 2)))}
        assert all(population(m) <= 2 for m in pairs.values())
        forced = hard & ~union(pairs.values())
        long = {i: masks(*rows[i], hard, 5) for i in indices if i in rows}
        short = {i: masks(*rows[i], hard, 4) for i in indices if i in rows}
        possible_first = {i: union(ms) for i, ms in long.items()}
        possible_second = {i: union(ms) for i, ms in short.items()}
        for i, left in long.items():
            need_from_right = forced & ~possible_first[i]
            for j, right in short.items():
                if need_from_right & ~possible_second[j] or (i, j) not in geometry:
                    continue
                center, edges = geometry[i, j]
                options = [(k, p, q, pairs[k]) for k, p, q in edges if k in pairs]
                edge_cover = union(m for _, _, _, m in options)
                uncovered = hard & ~edge_cover
                if uncovered & ~(possible_first[i] | possible_second[j]):
                    continue
                needs = {hard & ~(a | b) for a, b in product(left, right)
                         if not uncovered & ~(a | b)}
                needs = tuple(n for n in sorted(needs) if not any(m != n and not m & ~n for m in needs))
                if not needs:
                    continue
                counts["potential axis pairs", -1] += 1
                old = tuple(p for k, p in enumerate(OLD) if k not in dead)
                active = tuple((k, score) for k, (_, score) in rows.items())
                found = set()
                for need in needs:
                    for selected, first, second in selected_covers(need, options):
                        if selected in found:
                            continue
                        found.add(selected)
                        fixed = tuple(sorted(first | second | {center}))
                        moving = (i,) * (4 - len(first)) + (j,) * (3 - len(second))
                        count = len(moving)
                        remaining = hard
                        for axis in (i, j):
                            remaining &= ~possible_pivots(old, fixed, moving, axis,
                                                         hard & geometric_cover[axis], rows[axis][1])
                        if remaining & ~edge_cover:
                            continue
                        counts["potential templates", count] += 1
                        if not might_survive(old, fixed, moving, active, False):
                            continue
                        counts["separate line signs", count] += 1
                        supports = (i, j, *sorted(selected))
                        if not compatible_fixed_lines(old, fixed, moving, supports, False):
                            continue
                        counts["joint fixed-line signs", count] += 1
                        if count >= 2 and len(set(moving)) == 1:
                            if insert(old + fixed, LINES[moving[0]], count, 3) is None:
                                continue
                        survivors = (dead, (i, j), tuple(sorted(selected)), fixed, moving)
                        unresolved.add(survivors)
    assert sum(deletion_counts.values()) == 6783
    print("rotation orbit representatives", sorted(deletion_counts.items()))
    print("filter counts by number of moving points", sorted(counts.items()))
    print("unresolved templates", len(unresolved))
    for template in sorted(unresolved):
        print("unresolved", template)
    assert not unresolved


if __name__ == "__main__":
    main()
