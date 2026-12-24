"""Five axial additions and three collinear exterior additions in problem 15."""
from collections import Counter
from fractions import Fraction
from functools import cache, reduce
from itertools import combinations
from operator import or_

from audit_low_usefulness import LINES, OLD, ON, RICH, bits, meet, population, side
from seven_general15 import possible_pivots
from sixteen_five_old_axis15 import incident, possible_finish
from sixteen_five_outer15 import deletion_orbits, pivot_profile
from sixteen_general_bound15 import pivot_masks


@cache
def third_axes(arms):
    result = []
    for m, line in enumerate(LINES):
        if m in arms:
            continue
        hubs = {meet(line, LINES[i]) for i in arms}
        if None not in hubs and len(hubs) <= 3:
            result.append((m, tuple(sorted(hubs))))
    return tuple(result)


def three_masks(hard, rows):
    result = {}
    for i, (order, score) in rows.items():
        local = bits(j for j, p in enumerate(order) if hard & (1 << p))
        masks = {bits(p for j, p in enumerate(order) if mask & (1 << j))
                 for mask, _ in pivot_masks(len(order), local, score, 3)}
        assert all(population(m) <= 2 for m in masks)
        result[i] = masks
    return result


def templates(hard, rows, pairs):
    masks = three_masks(hard, rows)
    for n in range(3, 7):
        if population(hard) > 3 + 2 + 2*n:
            continue
        for arms in combinations(pairs, n):
            left = hard & ~reduce(or_, (pairs[i] for i in arms), 0)
            if population(left) > 5:
                continue
            for m, hubs in third_axes(arms):
                if m in masks:
                    remaining = {left & ~m_mask for m_mask in masks[m] if population(left & ~m_mask) <= 3}
                    if remaining:
                        yield arms, m, hubs, remaining


@cache
def hits_on_five(arms, l, m, hubs):
    if l in arms or l == m or any(not side(LINES[l], p) for p in hubs):
        return ()
    hits = {meet(LINES[l], LINES[i]) for i in arms}
    if None in hits or len(hits) > 5:
        return ()
    return tuple(sorted(hits))


def check_supported(old, hard, rows, pairs, axes, arms, m, hubs, remaining, counts):
    carriers = {l for mask in remaining for l in incident(mask)
                if l in rows and (not mask or any(not mask & ~a for a in axes.get(l, ())))}
    for l in carriers:
        hits = hits_on_five(arms, l, m, hubs)
        if not hits:
            continue
        k, q = 5 - len(hits), 3 - len(hubs)
        fixed = hubs + hits
        moving = (l,) * k + (m,) * q
        counts['layouts', len(arms), k, q] += 1
        todo = hard
        for i in (*arms, m, l):
            candidates = pairs[i] if i in arms else hard & bits(rows[i][0])
            todo &= ~possible_pivots(old, fixed, moving, i, candidates, rows[i][1])
        if not todo:
            counts['located', len(arms), k, q] += 1
            assert not possible_finish(old, fixed, (m,) * q, k, l), (m, l, arms, fixed)


@cache
def affine_order(point):
    x, y, z = point
    return Fraction(x, z), Fraction(y, z)


def placed_role(i, hard, rows, hubs, axial):
    line = LINES[i]
    order, score = rows[i]
    fixed = [(OLD[p], p) for p in order] + [(v, 21+j) for j, v in enumerate(hubs) if not side(line, v)]
    labels = [ix for _, ix in sorted(fixed, key=lambda item: affine_order(item[0]))]
    offset = score + sum(side(line, v) for v in hubs)
    outside = 5 - axial
    floor = min((abs(d) for j in range(outside+1) if abs(d := offset + 2*j - outside) >= 3), default=24)
    roles = set()
    for pos in range(len(labels) + 1 if axial else 1):
        sequence = labels[:pos] + [24] + labels[pos:] if axial else labels
        eligible = [lab for j, lab in enumerate(sequence) if abs(2*j+1-len(sequence)) > floor]
        covered = hard & bits(v for v in eligible if v < 21)
        exterior = bits(v-21 for v in eligible if 21 <= v < 24)
        roles.add((covered, exterior, int(24 in eligible)))
    return roles


def sparse_possible(hard, rows, arms, m, hubs):
    # All exterior coordinates in this surviving sparse branch are fixed.
    assert len(hubs) == 3
    options = [placed_role(m, hard, rows, hubs, 0)]
    for i in RICH:
        if i == m or i not in rows:
            continue
        choices = placed_role(i, hard, rows, hubs, 1)
        if i not in arms:
            choices |= placed_role(i, hard, rows, hubs, 0)
        options.append(choices)
    states = {(0, 0): 0}
    for choices in options:
        nxt = {}
        for (covered, exterior), axial in states.items():
            for o, e, a in choices:
                key = covered | o, exterior | e
                nxt[key] = max(nxt.get(key, -1), axial + a)
        states = nxt
    return any(e == 7 and population(hard & ~o) <= 1 and a >= 3 + population(hard & ~o)
               for (o, e), a in states.items())


def main():
    counts, sparse = Counter(), Counter()
    total = 0
    for dead in deletion_orbits():
        total += 1
        hard, rows, pairs, axes = pivot_profile(dead)
        old = tuple(p for pidx, p in enumerate(OLD) if pidx not in dead)
        for arms, m, hubs, remaining in templates(hard, rows, pairs):
            if min(map(population, remaining)) <= 1:
                sparse[len(arms), len(hubs), min(map(population, remaining))] += 1
                assert not sparse_possible(hard, rows, arms, m, hubs), (dead, m, arms)
            check_supported(old, hard, rows, pairs, axes, arms, m, hubs, remaining, counts)
    assert total == 6783
    print('all deletion orbit representatives', total)
    print('supported L using (phase, arms, free axial, free exterior)', sorted(counts.items()))
    print('sparse L using (arms, fixed exterior, minimum uncovered)', sorted(sparse.items()))


if __name__ == '__main__':
    main()
