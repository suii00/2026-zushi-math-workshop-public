"""Noncollinear exterior points with two or three selected original triangle sides."""
from collections import Counter
from functools import cache, reduce
from itertools import combinations
from operator import or_

from audit_low_usefulness import LINES, OLD, RICH, bits, meet, population, side
from seven_general15 import possible_pivots
from sixteen_five_old_axis15 import incident, possible_finish
from sixteen_five_outer15 import deletion_orbits, pivot_profile
from sixteen_five_three_axes15 import placed_role, three_masks


@cache
def at(i, j):
    return meet(LINES[i], LINES[j])


@cache
def rich_on(point):
    return {i for i in RICH if not side(LINES[i], point)}


def triangles():
    for a, b, c in combinations(range(len(LINES)), 3):
        hubs = at(a, b), at(a, c), at(b, c)
        if None in hubs or len(set(hubs)) != 3:
            continue
        tri = a, b, c
        transverse = tuple(sorted(set.union(*(rich_on(p) for p in hubs)) - set(tri)))
        if transverse:
            yield tri, hubs, transverse


def sparse(hard, rows, hubs, triples, join):
    options = []
    for i in set(RICH) | set(triples):
        if i not in rows:
            continue
        if i in triples:
            role = placed_role(i, hard, rows, hubs, 1)
        elif i == join:
            role = placed_role(i, hard, rows, hubs, 0)
        else:
            role = placed_role(i, hard, rows, hubs, 0) | placed_role(i, hard, rows, hubs, 1)
        options.append(role)
    states = {(0, 0): 0}
    for choices in options:
        nxt = {}
        for (old, exterior), axial in states.items():
            for o, e, a in choices:
                key = old | o, exterior | e
                nxt[key] = max(nxt.get(key, -1), axial + a)
        states = nxt
    return any(e == 7 and population(hard & ~o) <= 1 and a >= 3 + population(hard & ~o)
               for (o, e), a in states.items())


@cache
def fixed_axes(triples, join, hubs, arms, axis):
    if axis in (*triples, join, *arms) or any(not side(LINES[axis], p) for p in hubs):
        return ()
    hits = {meet(LINES[axis], LINES[i]) for i in (*triples, *arms)}
    if None in hits or len(hits) > 5:
        return ()
    if join is not None and any(not side(LINES[join], p) for p in hits):
        return ()
    return tuple(sorted(hits))


def check(old, hard, rows, pairs, axes, mask3, pattern, counts):
    triples, join, hubs, pool = pattern
    if population(hard) > 3 + 2*(3 + len(pool)):
        return
    if (join is not None and join not in pairs) or any(i not in rows for i in triples):
        return
    base = hard
    for i in triples:
        base &= ~mask3[i]
    if join is not None:
        base &= ~pairs[join]
    available = tuple(i for i in pool if i in pairs)
    if not available or population(base & ~reduce(or_, (pairs[i] for i in available), 0)) > 3:
        return

    checked_sparse = False
    for n in range(1, len(available) + 1):
        for arms in combinations(available, n):
            left = base & ~reduce(or_, (pairs[i] for i in arms), 0)
            if population(left) > 3:
                continue
            if population(left) <= 1 and not checked_sparse:
                checked_sparse = True
                counts[len(triples), 'sparse'] += 1
                assert not sparse(hard, rows, hubs, triples, join), (triples, join, hubs)
            for axis in incident(left):
                if axis not in rows or (left and not any(not left & ~m for m in axes.get(axis, ()))):
                    continue
                hits = fixed_axes(triples, join, hubs, arms, axis)
                if not hits:
                    continue
                k = 5 - len(hits)
                fixed = hubs + hits
                moving = (axis,) * k
                counts[len(triples), 'layouts', n, k] += 1
                todo = hard
                selected = (*triples, *arms, axis) + (() if join is None else (join,))
                for i in selected:
                    todo &= ~possible_pivots(old, fixed, moving, i, hard & bits(rows[i][0]), rows[i][1])
                if not todo:
                    counts[len(triples), 'located', n, k] += 1
                    assert not possible_finish(old, fixed, (), k, axis), (triples, join, hubs, arms, axis)


def main():
    counts, shapes = Counter(), Counter()
    items = []
    for tri, hubs, transverse in triangles():
        shapes[len(transverse), len(set(tri) & set(RICH))] += 1
        items.append((tri, None, hubs, transverse))
        for join in set(tri) & set(RICH):
            items.append((tuple(i for i in tri if i != join), join, hubs, transverse))
    for dead in deletion_orbits():
        hard, rows, pairs, axes = pivot_profile(dead)
        old = tuple(p for i, p in enumerate(OLD) if i not in dead)
        mask3 = {i: reduce(or_, v, 0) for i, v in three_masks(hard, rows).items()}
        assert all(population(m) <= 2 for m in mask3.values())
        for pat in items:
            check(old, hard, rows, pairs, axes, mask3, pat, counts)
    print('triangles by extra rich transversals and rich sides', sorted(shapes.items()))
    print('templates by triple count and stage', sorted(counts.items()))


if __name__ == '__main__':
    main()
