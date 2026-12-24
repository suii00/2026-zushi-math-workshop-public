"""Exclude two useful new triple lines that share a new point."""

from collections import Counter, defaultdict
from itertools import combinations, product

from four_triples import (
    OLD, LINES, RICH, cross, crossing, deletion_masks, dot, rich_at, signs, test_old,
)


ORIGIN = (0, 0, 1)
CENTRAL = rich_at(ORIGIN)
DELETIONS = tuple(combinations(range(len(OLD)), 3))


def meet(first, second):
    return crossing(*sorted((first, second))) if first != second else None


def exactly_two_triples(points):
    lines = Counter(cross(p, q) for p, q in combinations(points, 2))
    return sorted(lines.values()) == [1] * 9 + [3, 3]


def spokes(points, exclude):
    through = Counter(line for point in points for line in rich_at(point))
    return [line for line, count in through.items() if count == 1 and line not in exclude]


def geometries():
    fixed, moving, counts = set(), set(), Counter()

    def remember(points, k, side=None):
        expected = 6 if side is None else 5
        if len(set(points)) != expected:
            return
        pts = tuple(sorted(points))
        if side is None:
            if exactly_two_triples(pts):
                fixed.add(pts)
                counts[k, "fixed"] += 1
        else:
            moving.add((pts, side))
            counts[k, "moving"] += 1

    for left, right in combinations(range(len(LINES)), 2):
        common = meet(left, right)
        if common is None:
            continue
        sides = {left, right}
        edges = []
        by_left, by_right = defaultdict(list), defaultdict(list)
        for line in RICH:
            b, c = meet(left, line), meet(right, line)
            if b is None or c is None or b == common or c == common:
                continue
            edge = (b, c, line)
            edges.append(edge)
            by_left[b].append(edge)
            by_right[c].append(edge)

        def add_outsider(first, second):
            q = meet(first, second)
            if q is not None and dot(LINES[left], q) and dot(LINES[right], q):
                return q
            return None

        for b, c, line in edges:
            # Three crosses form the path B2--C1--B1--C2.
            for _, c2, line_b in by_left[b]:
                if c2 == c:
                    continue
                for b2, _, line_c in by_right[c]:
                    if b2 != b:
                        known = (common, b, b2, c, c2)
                        for spoke in spokes(known, sides | {line, line_b, line_c}):
                            remember(known, 3, spoke)

            # With one cross, three spokes force the outsider to be the unique
            # external intersection of three rich lines.
            if line not in CENTRAL and dot(LINES[left], ORIGIN) and dot(LINES[right], ORIGIN):
                known = {common, b, c}
                arms = []
                for spoke in CENTRAL:
                    targets = {p for p in known if dot(LINES[spoke], p) == 0}
                    targets.update(p for side in sides if (p := meet(side, spoke)) is not None)
                    arms.append(targets)
                for selected in product(*arms):
                    extra = set(selected) - known
                    # Otherwise all three spokes attach at P and the two ends
                    # of this cross, giving a forbidden third old line there.
                    assert extra
                    added_left = [p for p in extra if dot(LINES[left], p) == 0]
                    added_right = [p for p in extra if dot(LINES[right], p) == 0]
                    if len(added_left) <= 1 and len(added_right) <= 1:
                        side = right if not added_right else left if not added_left else None
                        remember(tuple(known | extra | {ORIGIN}), 1, side)

        for first, second in combinations(edges, 2):
            b, c, u = first
            b2, c2, v = second
            known = (common, *{b, b2}, *{c, c2})
            missing = left if b == b2 else right if c == c2 else None
            offered = spokes(known, sides | {u, v})
            # Both spokes attach at known points.
            for first_spoke, second_spoke in combinations(offered, 2):
                if (q := add_outsider(first_spoke, second_spoke)) is not None:
                    remember(known + (q,), 2, missing)
            # One spoke attaches at the only side point still unknown.
            if missing is not None:
                for second_spoke in RICH:
                    if any(dot(LINES[second_spoke], point) == 0 for point in known):
                        continue
                    p = meet(missing, second_spoke)
                    if p is None:
                        continue
                    for first_spoke in offered:
                        if (q := add_outsider(first_spoke, second_spoke)) is not None:
                            remember(known + (p, q), 2)
    return fixed, moving, counts


def can_survive_old_line_filter(points, masks):
    allowed = (1 << len(DELETIONS)) - 1
    for row, sides in zip(masks, zip(*(signs(p) for p in points))):
        center = sum(sides) + 6
        allowed &= row[center - 1] | row[center] | row[center + 1]
        if not allowed:
            return False
    return True


def main():
    masks, _ = deletion_masks()
    fixed, moving, counts = geometries()
    print("generated cases by number of cross pairs before deduplication", sorted(counts.items()), flush=True)
    print("distinct fixed configurations", len(fixed), "one-variable configurations", len(moving), flush=True)
    fixed_survivors = sum(bool(test_old(pts, masks)) for pts in fixed)
    moving_survivors = sum(can_survive_old_line_filter(pts, masks) for pts, _ in moving)
    print("fixed configurations surviving old determined lines", fixed_survivors)
    print("one-variable configurations surviving independent point signs", moving_survivors)
    assert fixed_survivors == moving_survivors == 0


if __name__ == "__main__":
    main()
