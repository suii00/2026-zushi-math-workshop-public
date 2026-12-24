"""Two four-new lines share one addition; three selected triples pass through the eighth."""
from collections import Counter
from functools import cache, reduce
from itertools import combinations
from operator import or_

from audit_low_usefulness import LINES, OLD, OLD_SET, RICH, bits, cross, meet, min_balance, population, side, signs
from line_parameter_sweep15 import can_meet_fixed_lines_in_pencil
from sixteen_five_four_sparse15 import pencil_lines
from sixteen_five_outer15 import deletion_orbits, pivot_profile
from sixteen_five_three_axes15 import three_masks
from sixteen_five_triangle15 import at, rich_on
from sixteen_general_bound15 import deletion_rows, pivot_masks


def pencils():
    intersections = {}
    for i, j in combinations(range(len(LINES)), 2):
        p = at(i, j)
        if p is not None:
            intersections.setdefault(p, set()).update((i, j))
    for p, lines in intersections.items():
        for triple in combinations(sorted(lines), 3):
            yield p, triple


@cache
def projection(line, rays):
    return tuple(meet(line, LINES[i]) for i in rays)


def assignments(p, rays):
    for i in RICH:
        if not side(LINES[i], p):
            continue
        hits = projection(LINES[i], rays)
        for j, a in enumerate(hits):
            for k, b in enumerate(hits):
                if j != k and a is not None and b is not None:
                    yield i, j, k, a, b


@cache
def whole(p, rays, a, b):
    if a == b or not side(a, p) or not side(b, p):
        return ()
    first, second = projection(a, rays), projection(b, rays)
    x = meet(a, b)
    if x is None or None in first or None in second or x in first or x in second:
        return ()
    return p, *first, *second, x


def disjoint(p, rays):
    seen = set()
    for (i, j, k, a, b), (o, s, u, c, d) in combinations(assignments(p, rays), 2):
        if i == o or j == s or k == u:
            continue
        axes = tuple(sorted((cross(a, c), cross(b, d))))
        if axes in seen:
            continue
        seen.add(axes)
        fresh = whole(p, rays, *axes)
        if fresh:
            yield fresh


def old_filter(deletions):
    all_deletions = (1 << len(deletions))-1
    scores = [{} for _ in LINES]
    for j, d in enumerate(deletions):
        for i, (_, v) in deletion_rows(d)[1].items():
            scores[i][v] = scores[i].get(v, 0) | (1 << j)
    allowed = [[all_deletions ^ reduce(or_, (row.get(v, 0) for v in range(-s-2, -s+3)), 0)
                for s in range(-8, 9)] for row in scores]
    order = sorted(range(len(LINES)), key=lambda i: sum(population(allowed[i][j]) for j in range(3, 14)))
    return all_deletions, allowed, order


@cache
def old_profile(dead):
    old = tuple(p for i, p in enumerate(OLD) if i not in dead)
    table = tuple((LINES[i], value[1]) for i, value in deletion_rows(dead)[1].items())
    return old, table


def check_disjoint(pencils_list, deletions, counts):
    full, allowed, order = old_filter(deletions)
    for p, rays in pencils_list:
        for fresh in disjoint(p, rays):
            counts['fixed layouts'] += 1
            rows = [signs(v) for v in fresh]
            left = full
            for i in order:
                left &= allowed[i][8+sum(row[i] for row in rows)]
                if not left:
                    break
            counts['pass original lines'] += population(left)
            while left:
                bit = left & -left
                left -= bit
                dead = deletions[bit.bit_length()-1]
                assert min_balance(old_profile(dead)[0]+fresh) <= 2, (dead, fresh)


@cache
def axis(anchors):
    points = sorted(set(anchors))
    if len(points) < 2:
        return None
    line = cross(points[0], points[1])
    return line if all(not side(line, p) for p in points[2:]) else ()


@cache
def partitions(mask):
    points = [i for i in range(21) if mask & (1 << i)]
    return tuple((tuple(OLD[i] for i in first), tuple(OLD[i] for i in points if i not in first))
                 for k in range(max(0, len(points)-3), min(3, len(points))+1)
                 for first in combinations(points, k))


def stars(p, rays):
    offers = tuple(assignments(p, rays))
    yield (), (), ()
    for i, j, k, a, b in offers:
        if j < k:
            yield (i,), (a,), (b,)
    for (i, _, _, a, b), (o, _, _, c, d) in combinations(offers, 2):
        if i != o and a == c and b != d:
            yield (i, o), (a,), tuple(sorted((b, d)))


def passes(old, table, fresh):
    if any(abs(score+sum(side(line, p) for p in fresh)) <= 2 for line, score in table):
        return False
    return min_balance(old+fresh) >= 3


@cache
def pencil_result(dead, p, rays, fixed_axis, anchor):
    if not side(fixed_axis, p) or anchor == p:
        return 'invalid'
    known_hits = projection(fixed_axis, rays)
    if None in known_hits:
        return 'invalid'
    carriers = (*[LINES[i] for i in rays], fixed_axis)
    through = [v for v in carriers if not side(v, anchor)]
    if len(through) > 1 or (through and anchor in OLD_SET):
        return 'invalid'
    known = (p, *known_hits) + ((anchor,) if through else ())
    if len(set(known)) != len(known):
        return 'invalid'
    moving = tuple(v for v in carriers if v not in through)
    old, table = old_profile(dead)
    checks = [(l, score+sum(side(l, x) for x in known)) for l, score in table]
    checks.sort(key=lambda row: abs(row[1]))
    if not can_meet_fixed_lines_in_pencil(anchor, moving, checks[:12], 3):
        return 'first twelve original lines'
    if not can_meet_fixed_lines_in_pencil(anchor, moving, checks, 3):
        return 'all original lines'
    base = old+known
    all_lines = {cross(a, b) for a, b in combinations(base, 2)}
    rows = [(l, sum(side(l, x) for x in base)) for l in all_lines]
    if not can_meet_fixed_lines_in_pencil(anchor, moving, rows, 3):
        return 'all base lines'
    for line in pencil_lines(moving, base, anchor):
        fresh = whole(p, rays, fixed_axis, line)
        assert not fresh or not passes(old, table, fresh), (dead, fresh)
    return 'full pencil'


def check_stars(pencils_list, deletions, census, results):
    diagrams = [(p, rays, tuple(stars(p, rays)), (None, *sorted(rich_on(p)-set(rays)))) for p, rays in pencils_list]
    for dead in deletions:
        hard, rows, pairs, _ = pivot_profile(dead)
        triple = {i: reduce(or_, v, 0) for i, v in three_masks(hard, rows).items()}
        assert all(population(m) <= 2 for m in triple.values())
        for order, score in rows.values():
            local = bits(j for j, v in enumerate(order) if hard & (1 << v))
            assert all(population(m) <= 3 for m, _ in pivot_masks(len(order), local, score, 4))
        old, table = old_profile(dead)
        for p, rays, shapes, pool in diagrams:
            if any(i not in triple for i in rays):
                continue
            initial = hard & ~reduce(or_, (triple[i] for i in rays), 0)
            for arms, first, second in shapes:
                if any(i not in pairs for i in arms):
                    continue
                uncovered = initial & ~reduce(or_, (pairs[i] for i in arms), 0)
                for px in pool:
                    if px is not None and px not in pairs:
                        continue
                    left = uncovered if px is None else uncovered & ~pairs[px]
                    if population(left) > 6:
                        continue
                    found = False
                    for us, vs in partitions(left):
                        a, b = (*first, *us), (*second, *vs)
                        l1, l2 = axis(a), axis(b)
                        if l1 == () or l2 == ():
                            continue
                        found = True
                        assert px is None, (dead, rays, arms, px)
                        if l1 and l2:
                            fresh = whole(p, rays, l1, l2)
                            if fresh:
                                results['fixed'] += 1
                                assert not passes(old, table, fresh), (dead, fresh)
                        else:
                            fixed, other = (l1, b) if l1 else (l2, a)
                            assert fixed and len(other) == 1
                            results[pencil_result(dead, p, rays, fixed, other[0])] += 1
                    if found:
                        census[len(arms), px is not None, population(left)] += 1


def main():
    all_pencils, deletions = list(pencils()), list(deletion_orbits())
    disjoint_counts, census, results = Counter(), Counter(), Counter()
    check_disjoint(all_pencils, deletions, disjoint_counts)
    check_stars(all_pencils, deletions, census, results)
    print('original three-line pencils', len(all_pencils))
    print('disjoint ordinary arms', sorted(disjoint_counts.items()))
    print('star templates by arms, shared join and uncovered old pivots', sorted(census.items()))
    print('star checks', sorted(results.items()))


if __name__ == '__main__':
    main()
