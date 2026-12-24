"""Complete the five-on-a-line case with twelve hard old pivots."""

from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations
from operator import or_

from audit_low_usefulness import LINES, OLD, OLD_SET, bits, cross, meet, min_balance, population, side
from collinear_insert15 import insert
from seven_general15 import might_survive, possible_pivots, samples_on_line
from sixteen_five_outer15 import OLD_JOIN, ORIGIN, deletion_orbits, match, pivot_profile


@lru_cache(None)
def five_layouts(axis, arms):
    hits = {meet(LINES[i], LINES[axis]) for i in arms}
    if None in hits:
        return ()
    result = set()
    for free in arms:
        for matching in match(tuple(i for i in arms if i != free)):
            hubs = {meet(LINES[i], LINES[j]) for i, j in matching}
            if None in hubs or ORIGIN in hubs or len(hubs) != 2:
                continue
            if any(not side(LINES[axis], p) for p in hubs):
                continue
            fixed = tuple(sorted(hubs | hits))
            if all(sum(not side(LINES[i], p) for p in fixed) == 2 - (i == free) for i in arms):
                result.add((fixed, free, 5 - len(hits)))
    return tuple(sorted(result))


def five_arms(dead, hard, rows, pairs, axes, old, counts):
    active = [(i, item[1]) for i, item in rows.items()]
    for chosen in combinations(pairs, 5):
        uncovered = hard & ~reduce(or_, (pairs[i] for i in chosen), 0)
        assert population(uncovered) >= 2
        if population(uncovered) > 3:
            continue
        pts = [j for j in range(21) if uncovered & (1 << j)]
        axis = OLD_JOIN[frozenset(pts[:2])]
        if axis in chosen or not any(not uncovered & ~m for m in axes.get(axis, ())):
            continue
        counts["covers", 0] += 1
        for fixed, free, remaining in five_layouts(axis, chosen):
            counts["layouts", remaining] += 1
            moving = (free,) + (axis,) * remaining
            todo = hard
            for i in (*chosen, axis):
                candidates = hard & bits(rows[i][0]) if i == axis else pairs[i]
                todo &= ~possible_pivots(old, fixed, moving, i, candidates, rows[i][1])
            if todo:
                continue
            counts["located", remaining] += 1
            assert not might_survive(old, fixed, moving, active, False), (dead, axis, chosen)


@lru_cache(None)
def six_hubs(arms):
    result = []
    for matching in match(arms):
        off = tuple(meet(LINES[i], LINES[j]) for i, j in matching)
        if None in off or ORIGIN in off or len(set(off)) != 3:
            continue
        if any(sum(not side(LINES[i], p) for p in off) != 1 for i in arms):
            continue
        # Six transversal lines hit only five new points of the carrier.
        knots = {meet(LINES[i], LINES[j]) for i, j in combinations(arms, 2)} - set(off) - {None}
        if knots:
            result.append((matching, off, tuple(sorted(knots))))
    return tuple(result)


def required_old(rows, pairs, hard, hubs):
    # Every off-axis hub needs a rotation pivot on one of its two selected rich lines.
    masks = {0}
    for first, second in hubs:
        alternatives = set()
        for serves, other in ((first, second), (second, first)):
            if len(rows[serves][0]) == 5:
                alternatives.add(pairs[serves] | pairs[other])
            else:
                for j in range(21):
                    if pairs[serves] & (1 << j):
                        alternatives.add((1 << j) | pairs[other])
        masks = {m | new for m in masks for new in alternatives}
    rest = {hard & ~m for m in masks}
    return tuple(m for m in rest if population(m) <= 3 and
                 not any(other != m and not other & ~m for other in rest))


@lru_cache(None)
def carriers(required, knots):
    pts = [OLD[j] for j in range(21) if required & (1 << j)]
    if len(pts) >= 2:
        line = cross(pts[0], pts[1])
        if any(side(line, p) for p in pts[2:]):
            return ()
        return (line,) if any(not side(line, p) for p in knots) else ()
    assert len(pts) == 1
    return tuple({cross(pts[0], p) for p in knots})


@lru_cache(None)
def six_fixed(arms, off, line):
    if any(not side(line, p) for p in off):
        return None
    hits = {meet(LINES[i], line) for i in arms}
    if None in hits or len(hits) > 5:
        return None
    return tuple(sorted(set(off) | hits))


def six_arms(dead, hard, rows, pairs, old, counts):
    for chosen in combinations(pairs, 6):
        uncovered = hard & ~reduce(or_, (pairs[i] for i in chosen), 0)
        if population(uncovered) > 3:
            continue
        for hubs, off, knots in six_hubs(chosen):
            rest = required_old(rows, pairs, hard, hubs)
            if not rest:
                continue
            least = min(map(population, rest))
            counts["hub allocations", least] += 1
            assert least >= 1, (dead, chosen, hubs)
            for line in {k for m in rest for k in carriers(m, knots)}:
                fixed = six_fixed(chosen, off, line)
                if fixed is None:
                    continue
                remaining = 8 - len(fixed)
                counts["fixed hubs and axis", remaining] += 1
                base = old + fixed
                if min_balance(base) + remaining <= 2:
                    continue
                counts["axis insertion", remaining] += 1
                if remaining >= 2:
                    assert insert(base, line, remaining, 3) is None, (dead, line, fixed)
                elif remaining == 1:
                    assert not any(min_balance(base + (p,)) >= 3 for p in samples_on_line(line, OLD + fixed)
                                   if p not in OLD_SET and p not in fixed)
                else:
                    raise AssertionError((dead, line, fixed))


def main():
    five, six = Counter(), Counter()
    tested = 0
    for dead in deletion_orbits():
        hard, rows, pairs, axes = pivot_profile(dead)
        if population(hard) != 12:
            continue
        tested += 1
        old = tuple(p for i, p in enumerate(OLD) if i not in dead)
        five_arms(dead, hard, rows, pairs, axes, old, five)
        six_arms(dead, hard, rows, pairs, old, six)
    assert tested == 3133
    print("twelve-hard deletion orbit representatives", tested)
    print("five transversals", sorted(five.items()))
    print("six transversals", sorted(six.items()))


if __name__ == "__main__":
    main()
