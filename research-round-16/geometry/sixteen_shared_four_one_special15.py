"""Two shared four-new lines, two selected triples, one ordinary and one exterior hard pair support."""

from collections import Counter
from functools import cache, lru_cache, reduce
from itertools import combinations
from operator import or_

from audit_low_usefulness import OLD, LINES, OLD_SET, min_balance, side
from collinear_insert15 import insert
from four_triples import cross, dot
from line_parameter_sweep15 import can_meet_fixed_lines_in_pencil
from mixed_axis_sweep15 import may_pass
from sixteen_five_old_axis15 import incident
from sixteen_five_outer15 import deletion_orbits, pivot_profile
from sixteen_five_three_axes15 import three_masks
from sixteen_five_triangle15 import at, rich_on
from sixteen_shared_four_two_few15 import four_masks
from two_carrier_insert15 import two_carriers
from two_hubs_twenty15 import location


@lru_cache(None)
def pencils():
    out = []
    for a, b in combinations(range(len(LINES)), 2):
        p = at(a, b)
        if p:
            out.extend((a, b, q, p) for q in sorted(rich_on(p) - {a, b}))
    return out


def uncover(mask):
    yield mask
    for j in range(21):
        if mask & (1 << j):
            yield mask ^ (1 << j)


def plans(d):
    h, rows, pairs, _ = pivot_profile(d)
    if h.bit_count() > 12:
        return
    tri = {i: reduce(or_, ms, 0) for i, ms in three_masks(h, rows).items()}
    fm = four_masks(h, rows)
    for a, b, q, p in pencils():
        if q not in pairs or a not in tri or b not in tri:
            continue
        rest = h & ~(tri[a] | tri[b] | pairs[q])
        if rest.bit_count() > 6:
            continue
        for r, m in pairs.items():
            if r in (q, a, b) or not side(LINES[r], p):
                continue
            todo = rest & ~m
            assert todo.bit_count() >= 2
            if todo.bit_count() > 4:
                continue
            for vm in uncover(todo):
                for v in incident(vm):
                    if (
                        v not in fm
                        or v in (a, b, q, r)
                        or not any((vm & ~mask) == 0 for mask in fm[v])
                    ):
                        continue
                    b1, b2, hit = at(a, v), at(b, v), at(r, v)
                    if not b1 or not b2 or not hit or len({p, b1, b2}) != 3:
                        continue
                    yield a, b, q, r, v, todo ^ vm


ORIGINAL = set(LINES)


def put(placed, i, p):
    if p is None or p in OLD_SET:
        return False
    if i in placed:
        return placed[i] == p
    if p in placed.values():
        return False
    placed[i] = p
    return True


# 0=P, 1,2,3 exclusive U; 4,5,6 exclusive V; 7=X
@cache
def scheme(a, b, q, r, v):
    t = (a, b)
    p = at(a, b)
    b1, b2 = at(a, v), at(b, v)
    rv = at(r, v)
    qv = at(q, v)
    results = []
    for i in (1, 2, 3):
        for j in (4, 5, 6):
            fs = {0: p, 4: b1, 5: b2}
            if not put(fs, j, rv):
                continue
            if i < 3 and not put(fs, i, at(t[i - 1], r)):
                continue
            for k in (3, 6, 7):
                f = dict(fs)
                if k in (6, 7) and not put(f, k, qv):
                    continue
                if i == 3 and k == 3 and not put(f, 3, at(q, r)):
                    continue
                lines = {
                    a: {0, 1, 4},
                    b: {0, 2, 5},
                    q: {0, k},
                    r: {i, j},
                    v: {4, 5, 6, 7},
                }
                if any(
                    (not side(LINES[l], point)) != (index in belong)
                    for l, belong in lines.items()
                    for index, point in f.items()
                ):
                    continue
                results.append((i, k, tuple(sorted(f.items()))))
    return tuple(results)


@cache
def baseinfo(d):
    hard, rows, _, _ = pivot_profile(d)
    return hard, rows, tuple(p for i, p in enumerate(OLD) if i not in d)


@lru_cache(200000)
def mask_bound(d, l, r, known):
    h, rows, _ = baseinfo(d)
    order, score = rows[l]
    extras = [p for p in known if not side(LINES[l], p)]
    missing = r - len(extras)
    if missing < 0:
        return 0
    outside = 8 - len(known) - missing
    score += sum(side(LINES[l], p) for p in known)
    cut = min(
        (abs(s) for j in range(outside + 1) if abs(s := score + 2 * j - outside) >= 3),
        default=25,
    )
    s = len(order) + r
    result = 0
    for i in order:
        rank = sum(location(OLD[z]) < location(OLD[i]) for z in order) + sum(
            location(p) < location(OLD[i]) for p in extras
        )
        if max(abs(2 * rank + 1 - s), abs(2 * (rank + missing) + 1 - s)) > cut:
            result |= 1 << i
    return result & h


def finish(d, known, mv):
    h, rows, old = baseinfo(d)
    base = old + known
    if not mv:
        return min_balance(base) <= 2
    if len(set(mv)) == 1:
        return insert(base, mv[0], len(mv), 3) is None
    assert len(mv) == 2
    return (
        not may_pass(base, mv[0], 0, *mv, minimum=3)
        or two_carriers(base, *mv, 3) is None
    )


def after_axis(d, a, b, q, r, v, i, k, known, axis):
    placed = dict(known)
    for index, l in ((1, a), (2, b), (7, v)):
        if not put(placed, index, cross(axis, LINES[l])):
            return
    if i == 3 and not put(placed, 3, cross(axis, LINES[r])):
        return
    if k == 3 and not put(placed, 3, cross(axis, LINES[q])):
        return
    if any(not p[2] for p in placed.values()):
        return
    if any((not dot(axis, p)) != (j in (1, 2, 3, 7)) for j, p in placed.items()):
        return
    left = tuple(axis if j == 3 else LINES[v] for j in (3, 6) if j not in placed)
    yield tuple(placed.values()), left


def pencil_case(d, a, b, q, r, v, i, k, known, need):
    placed = dict(known)
    assert not need and k == 3 and 6 in placed
    base = tuple(p for j, p in enumerate(OLD) if j not in d) + tuple(placed.values())
    axis_slots = (1, 2, 3, 7)
    [anchor] = [placed[j] for j in axis_slots if j in placed]
    carriers = tuple(
        LINES[l] for j, l in zip(axis_slots, (a, b, q, v)) if j not in placed
    )
    profile = [
        (line, sum(side(line, p) for p in base))
        for line in {cross(p, h) for p, h in combinations(base, 2)}
    ]
    assert not can_meet_fixed_lines_in_pencil(anchor, carriers, profile, 3)


def main():
    counts = Counter()
    parameter_cases = set()
    checked = set()
    for d in deletion_orbits():
        hard, rows, old = baseinfo(d)
        for a, b, q, r, v, assigned in plans(d):
            counts["initial hard masks", bool(assigned)] += 1
            for i, k, known in scheme(a, b, q, r, v):
                points = tuple(p for _, p in known)
                covered = reduce(
                    or_,
                    (
                        mask_bound(d, l, n, points)
                        for l, n in ((a, 3), (b, 3), (q, 2), (r, 2), (v, 4))
                    ),
                    0,
                )
                remaining = hard & ~covered
                if remaining.bit_count() > 1 or (assigned and remaining & ~assigned):
                    continue
                need = assigned | remaining
                anchors = [p for j, p in known if j in (1, 2, 3, 7)]
                choices = [OLD[need.bit_length() - 1]] if need else old
                counts["pass located old ranks", bool(need), len(anchors)] += 1
                if len(anchors) >= 2:
                    axes = {cross(anchors[0], anchors[1])}
                elif anchors:
                    axes = {cross(anchors[0], p) for p in choices}
                else:
                    axes = set()
                for axis in axes - ORIGINAL:
                    if need and side(axis, choices[0]):
                        continue
                    for fixed, moving in after_axis(
                        d, a, b, q, r, v, i, k, known, axis
                    ):
                        if (d, fixed, moving) in checked:
                            continue
                        checked.add((d, fixed, moving))
                        counts["fixed-axis layouts", len(moving)] += 1
                        assert finish(d, fixed, moving), (d, fixed, moving)
                if len(anchors) < 2 and (not anchors or not need):
                    parameter_cases.add((d, a, b, q, r, v, i, k, known, need))
    for case in parameter_cases:
        pencil_case(*case)
    print("selected triple pairs with a special support", len(pencils()))
    print("placement census", sorted(counts.items()))
    print("free-axis pencils eliminated by base lines", len(parameter_cases))


if __name__ == "__main__":
    main()
