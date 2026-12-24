"""Two triple witnesses and at most one further two-new hard support."""
from collections import Counter
from functools import cache, reduce
from itertools import combinations
from operator import or_

from audit_low_usefulness import LINES, OLD, RICH, bits, population, side
from seven_general15 import possible_pivots
from sixteen_five_old_axis15 import incident
from sixteen_five_outer15 import deletion_orbits, pivot_profile
from sixteen_five_three_axes15 import affine_order, three_masks
from sixteen_five_triangle15 import at
from sixteen_general_bound15 import pivot_masks


def four_masks(hard, rows):
    result = {}
    for i, (order, score) in rows.items():
        relevant = bits(j for j, p in enumerate(order) if hard & (1 << p))
        result[i] = {bits(p for j, p in enumerate(order) if m & (1 << j))
                     for m, _ in pivot_masks(len(order), relevant, score, 4)}
        assert all(population(mask) <= 3 for mask in result[i])
    return result


@cache
def unordered_partitions(mask):
    indices = [i for i in range(21) if mask & (1 << i)]
    sides = (bits(group) for k in range(max(0, len(indices)-3), min(3, len(indices))+1)
             for group in combinations(indices, k))
    return tuple((left, mask & ~left) for left in sides if left <= (mask & ~left))


@cache
def base_points(a, b, u, v):
    fixed = tuple(at(q, t) for q in (a, b) for t in (u, v)) + (at(a, b), at(u, v))
    return fixed if None not in fixed and len(set(fixed)) == 6 else ()


def placements(a, b, arm, base):
    if arm is None:
        yield base, (a, b)
        return
    needed = 2 - sum(not side(LINES[arm], q) for q in base)
    if 0 <= needed <= 2:
        for selected in combinations((a, b), needed):
            new = tuple(at(i, arm) for i in selected)
            if None not in new and len(set(new) | set(base)) == len(base)+len(new):
                yield base+new, tuple(i for i in (a, b) if i not in selected)


def supported(dead, hard, rows, pairs, triples, fours, counts):
    old = tuple(p for i, p in enumerate(OLD) if i not in dead)
    unions = {i: reduce(or_, ms, 0) for i, ms in triples.items()}
    for u, v in combinations(rows, 2):
        if at(u, v) is None:
            continue
        rest = hard & ~(unions[u] | unions[v])
        if population(rest) > 8:
            continue
        for arm in (None, *pairs):
            if arm in (u, v):
                continue
            left = rest if arm is None else rest & ~pairs[arm]
            if population(left) > 6:
                continue
            for ma, mb in unordered_partitions(left):
                for a in incident(ma):
                    if a not in fours or a in (u, v, arm) or not any(not ma & ~m for m in fours[a]):
                        continue
                    for b in incident(mb):
                        if b not in fours or b in (a, u, v, arm) or not any(not mb & ~m for m in fours[b]):
                            continue
                        base = base_points(a, b, u, v)
                        if not base:
                            continue
                        for fixed, moving in placements(a, b, arm, base):
                            counts[arm is not None, len(moving)] += 1
                            todo = hard
                            for i in (a, b, u, v) + (() if arm is None else (arm,)):
                                todo &= ~possible_pivots(old, fixed, moving, i, hard & bits(rows[i][0]), rows[i][1])
                            assert todo, (dead, a, b, u, v, arm, fixed, moving)


def roles(i, rows, hard, known, r):
    line = LINES[i]
    order, score = rows[i]
    entries = [(OLD[p], p) for p in order] + [(pt, 21+j) for j, pt in enumerate(known) if not side(line, pt)]
    labels = [j for _, j in sorted(entries, key=lambda entry: affine_order(entry[0]))]
    unknown = r - sum(j >= 21 for j in labels)
    if unknown < 0:
        return ()
    outside = 8-len(known)-unknown
    score += sum(side(line, p) for p in known)
    floor = min((abs(d) for j in range(outside+1) if abs(d := score+2*j-outside) >= 3), default=24)
    size = len(labels)+unknown
    eligible = {j for j in range(size) if abs(2*j+1-size) > floor}
    result = set()
    for positions in combinations(range(size), unknown):
        fixed_labels = iter(labels)
        sequence = [24 if j in positions else next(fixed_labels) for j in range(size)]
        good = [sequence[j] for j in eligible]
        result.add((hard & bits(j for j in good if j < 21),
                    bits(j-21 for j in good if 21 <= j < 24), good.count(24)))
    return result


def check_sparse(hard, rows, masks, lines):
    v, t1, t2, _ = lines
    points = at(t1, t2), at(t1, v), at(t2, v)
    if None in points or len(set(points)) < 3:
        return False
    options = []
    for i, r, must in zip(lines, (4, 3, 3, 2), masks):
        choices = {(x, a) for covered, x, a in roles(i, rows, hard, points, r) if not must & ~covered}
        if not choices:
            return False
        options.append(choices)
    for i in RICH:
        if i in lines or i not in rows:
            continue
        choices = {(x, a) for r in (0, 1, 2) for _, x, a in roles(i, rows, hard, points, r)}
        if choices:
            options.append(choices)
    states = {0: 0}
    for choices in options:
        nxt = {}
        for mask, total in states.items():
            for known, extra in choices:
                key = mask | known
                nxt[key] = max(nxt.get(key, -1), total + extra)
        states = nxt
    return states.get(7, 0) >= 4


def sparse(hard, rows, pairs, triples, fours):
    total = 0
    double = {i: [m for m in ms if population(m) == 2] for i, ms in triples.items()}
    for a, b in combinations((i for i, options in double.items() if options), 2):
        if at(a, b) is None:
            continue
        for am in double[a]:
            for bm in double[b]:
                if am & bm:
                    continue
                for arm, pm in pairs.items():
                    if arm in (a, b) or population(pm) != 2 or pm & (am | bm):
                        continue
                    rest = hard & ~(am | bm | pm)
                    for u in range(21):
                        if not rest & (1 << u):
                            continue
                        vm = rest & ~(1 << u)
                        for v in incident(vm):
                            if v not in (a, b, arm) and v in fours and vm in fours[v]:
                                total += 1
                                assert not check_sparse(hard, rows, (vm, am, bm, pm), (v, a, b, arm))
    return total


def main():
    counts, sparse_total = Counter(), 0
    for dead in deletion_orbits():
        hard, rows, pairs, _ = pivot_profile(dead)
        if population(hard) > 12:
            continue
        triples, fours = three_masks(hard, rows), four_masks(hard, rows)
        assert all(population(reduce(or_, ms, 0)) <= 2 for ms in triples.values())
        supported(dead, hard, rows, pairs, triples, fours, counts)
        if population(hard) == 10:
            sparse_total += sparse(hard, rows, pairs, triples, fours)
    print('both supported by presence of arm and number of free points', sorted(counts.items()))
    print('one sparse axis extremal count', sparse_total)


if __name__ == '__main__':
    main()
