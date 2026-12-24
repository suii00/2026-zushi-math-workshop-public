"""Four ordinary rich arms in the two-triple shared four/four configuration."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations

from audit_low_usefulness import LINES, RICH, cross, meet, min_balance, population, side, signs
from sixteen_five_outer15 import deletion_orbits
from sixteen_five_triangle15 import at, rich_on
from sixteen_shared_four_three15 import old_filter, old_profile


ORIGINAL = {line: i for i, line in enumerate(LINES)}
THROUGH = defaultdict(set)
for first, second in combinations(range(len(LINES)), 2):
    point = at(first, second)
    if point:
        THROUGH[point].update((first, second))
RICH_HITS = {i: {at(i, j) for j in range(len(LINES))} - {None} for i in RICH}


@lru_cache(maxsize=100000)
def hit(axis, i):
    return meet(axis, LINES[i])


def axes(arms):
    candidates = set()
    for i, j in combinations(arms, 2):
        q = at(i, j)
        if q:
            for g in arms:
                if side(LINES[g], q):
                    candidates.update(cross(q, p) for p in RICH_HITS[g])
    for axis in candidates:
        if ORIGINAL.get(axis) in arms:
            continue
        hits = {hit(axis, i) for i in arms}
        if None not in hits and len(hits) <= 3:
            assert len(hits) >= 2
            yield axis, hits


def ray_pairs(axis, hits, arms):
    supported = {i for q in hits for i in THROUGH.get(q, ()) if i not in arms and LINES[i] != axis}
    if len(hits) == 3:
        return {(u, v) for u, v in combinations(sorted(supported), 2)
                if at(u, v) and hit(axis, u) != hit(axis, v)}
    result = set()
    for u in supported:
        x = hit(axis, u)
        for v in range(len(LINES)):
            if v == u or v in arms or not at(u, v):
                continue
            y = hit(axis, v)
            if y and y != x and len(hits | {x, y}) <= 3:
                result.add(tuple(sorted((u, v))))
    return result


def layouts(arms):
    panels = defaultdict(list)
    for axis, hits in axes(arms):
        for rays in ray_pairs(axis, hits, arms):
            panels[rays].append((axis, hits))
    for rays, candidate in panels.items():
        p = at(*rays)
        for (u, hu), (v, hv) in combinations(candidate, 2):
            if u in ORIGINAL and v in ORIGINAL:
                continue
            if not side(u, p) or not side(v, p):
                continue
            x = meet(u, v)
            if x is None:
                continue
            left = hu | {hit(u, i) for i in rays}
            right = hv | {hit(v, i) for i in rays}
            if left & right or x in (left | right):
                continue
            fixed = tuple(sorted(left | right | {x, p}))
            assert len(fixed) == 8, (arms, rays, u, v)
            yield fixed


def main():
    deletions = list(deletion_orbits())
    full, allowed, order = old_filter(deletions)
    counts = Counter()
    assert all(len(rich_on(p) - {i, j}) <= 1 for i, j in combinations(range(len(LINES)), 2) if (p := at(i, j)))
    for arms in combinations(RICH, 4):
        for fresh in layouts(arms):
            rows = [signs(p) for p in fresh]
            available = full
            for i in order:
                available &= allowed[i][8+sum(row[i] for row in rows)]
                if not available:
                    break
            counts['eight-point placements'] += 1
            counts['original-line survivors'] += population(available)
            while available:
                bit = available & -available
                available -= bit
                dead = deletions[bit.bit_length()-1]
                assert min_balance(old_profile(dead)[0]+fresh) <= 2, (dead, fresh)
    print(sorted(counts.items()))


if __name__ == '__main__':
    main()
