"""Independent subset search, using only the 21 homogeneous input points."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import gcd
from pathlib import Path
import re

SOURCE = Path(__file__).resolve().parents[2] / "research-round-6/geometry/OldLines15.lean"
OLD = [tuple(map(int, p)) for p in re.findall(r"⟨(-?\d+),(-?\d+),(\d+)⟩", SOURCE.read_text())]
assert len(OLD) == 21
assert all((x*c, y*c) < (a*z, b*z) for (x, y, z), (a, b, c) in zip(OLD, OLD[1:]))


def cross(u, v):
    x, y, z = u
    a, b, c = v
    triple = (y*c - z*b, z*a - x*c, x*b - y*a)
    scale = gcd(*triple)
    if next(i for i in reversed(triple) if i) < 0:
        scale *= -1
    return tuple(i // scale for i in triple)


def mask(values):
    return sum(1 << i for i in values)


def sign(line, point):
    a, b, c = line
    x, y, z = point
    value = a*x + b*y + c*z
    return (value > 0) - (value < 0)


def catalogue():
    lines = sorted({cross(u, v) for u, v in combinations(OLD, 2)})
    data = []
    for line in lines:
        sides = [sign(line, p) for p in OLD]
        on, pos, neg = [mask(i for i, s in enumerate(sides) if s == k) for k in (0, 1, -1)]
        data.append((on, pos, neg))
    thin = [i for i, (on, _, _) in enumerate(data) if on.bit_count() == 2]
    rich = sorted(set(range(len(lines))) - set(thin))
    intersections = defaultdict(set)
    for i, j in combinations(range(len(lines)), 2):
        point = cross(lines[i], lines[j])
        if point[2] and point not in OLD:
            intersections[point].update([i, j])
    origin = intersections.pop((0, 0, 1))
    assert len(origin) == 3 and origin <= set(rich)
    for i in origin:
        indices = [j for j in range(21) if data[i][0] >> j & 1]
        assert len(indices) == 3
        assert any(OLD[j][1] < 0 for j in indices) and any(OLD[j][1] > 0 for j in indices)
    sites = []
    for through in intersections.values():
        if len(through) >= 3:
            small = through.intersection(thin)
            large = through.intersection(rich)
            assert len(large) <= 2
            sites.append((tuple(small), mask(large)))
    print("lines", len(thin), len(rich), "sites", len(sites), flush=True)
    return data, thin, rich, sites


DATA, THIN, RICH, SITES = catalogue()


@cache
def choices(kept, score, count):
    # Interleave the additions among the retained points in affine order.
    old = [i for i in range(21) if kept >> i & 1]
    total = len(old) + count
    outside = 9-count
    roles = set()
    for plus in range(outside+1):
        delta = abs(score + 2*plus-outside)
        if delta < 3:
            continue
        ends = {k for k in range(total) if abs(2*k+1-total) > delta}
        if not ends:
            continue
        for placed in combinations(range(total), count):
            order = [k for k in range(total) if k not in placed]
            covered = mask(i for i, k in zip(old, order) if k in ends)
            roles.add((covered, len(ends.intersection(placed))))
    return roles



def rich_profiles(kept, limit):
    easy = 0
    options = []
    for i in RICH:
        on, pos, neg = DATA[i]
        held = kept & on
        if held.bit_count() < 3:
            continue
        score = (kept & pos).bit_count() - (kept & neg).bit_count()
        acts = []
        for count in range(3):
            for covered, new in choices(held, score, count):
                if count < 2:
                    easy |= covered
                if count and (new or covered):
                    acts.append((count, covered, new))
        if acts:
            options.append((i, acts))
    hard = kept & ~easy
    # Upper bound on the total number of distinct roles above cost.
    extra = sum(max(0, max((covered & hard).bit_count()+new-c for c, covered, new in acts))
                for _, acts in options)
    if hard.bit_count()+9 > 12 + limit + extra:
        return {}
    table = {(0, 0, hard): 0}
    for i, acts in options:
        updated = table.copy()
        for (used, rays, missing), fresh in table.items():
            for c, covered, new in acts:
                if used+c <= limit:
                    key = used+c, rays | (1 << i), missing & ~covered
                    updated[key] = max(updated.get(key, -1), fresh+new)
        table = updated
    profiles = defaultdict(set)
    for (used, rays, missing), fresh in table.items():
        if missing.bit_count() + max(0, 9-fresh) <= 12:
            profiles[used, rays].add(missing)
    return profiles


def forced_axes(sites, selected, cost):
    # A site can pay a single bonus, or two if all four lines occur.
    values = [set() for _ in range(cost+1)]
    values[0].add(0)
    for axes, rich in sites:
        active = (rich & selected).bit_count()
        for gain in range(cost-1, -1, -1):
            if not values[gain]:
                continue
            for size in range(3-active, len(axes)+1):
                step = size+active-2
                for part in combinations(axes, size):
                    add = mask(part)
                    for previous in values[gain]:
                        union = previous | add
                        if union.bit_count() <= 6:
                            values[min(cost, gain+step)].add(union)
    return values[cost]


def main():
    histogram = Counter()
    checked = Counter()
    for dead in combinations(range(21), 6):
        kept = (1 << 21)-1-mask(dead)
        eligible = set()
        for i in THIN:
            on, pos, neg = DATA[i]
            if on & kept == on and abs((kept & pos).bit_count() - (kept & neg).bit_count()) <= 9:
                eligible.add(i)
        possible = mask(i for i in RICH if (DATA[i][0] & kept).bit_count() >= 3)
        sites = [(tuple(eligible.intersection(axes)), rich) for axes, rich in SITES
                 if len(eligible.intersection(axes)) + (rich & possible).bit_count() >= 3]
        # Truncate the preliminary bound at seven, then check that it is
        # always smaller. A value of seven would require a wider search.
        upper = sum(len(axes)+(rich & possible).bit_count()-2 for axes, rich in sites)
        cap = next((k for k in range(min(7, upper), 3, -1)
                    if forced_axes(sites, possible, k)), 3)
        assert cap < 7
        histogram[cap] += 1
        # Even when no four bonus units are possible, test costs 0..3.
        for cost, selected in rich_profiles(kept, cap):
            checked[cost] += 1
            assert not forced_axes(sites, selected, cost), (dead, cost, selected)
    assert sum(histogram.values()) == 54264
    print("cap (values <= 3 grouped at 3)", sorted(histogram.items()))
    print("rich line sets checked by cost", sorted(checked.items()))
    print("unresolved 0")


if __name__ == "__main__":
    main()
