"""Nonrich axial lines and an exterior point on at most one original rich line."""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations

from audit_low_usefulness import BASE, LINES, OLD, OLD_SET, OLD_SIGNS, ON, RICH, cross, population, side
from collinear_insert15 import insert
from collinear_nineteen15 import deletion_orbits, pivot_profile
from nineteen_four_collinear15 import axis_options, possible_old_masks
from sixteen_five_four_sparse15 import fixed_lines_pass
from twenty_general15 import incidence


ORIGIN = (0, 0, 1)
OLD_AXES = frozenset(LINES)
RICH_IDS = frozenset(RICH)
THIN_IDS = tuple(i for i in range(len(LINES)) if i not in RICH_IDS)


def finite_hit(first, second):
    q = cross(first, second)
    return q if q is not None and q[2] and q not in OLD_SET else None


@lru_cache(maxsize=20000)
def rich_groups(axis):
    result = defaultdict(set)
    for i in RICH:
        if (q := finite_hit(axis, LINES[i])) is not None:
            result[q].add(i)
    return result


@lru_cache(maxsize=200000)
def thin_hit(axis, i):
    return finite_hit(axis, LINES[i])


def anchored(rich, thin):
    return len(rich) >= 2 or (len(rich) == 1 and len(thin) >= 2)


def geometry_upper(axis, r, t, point_roles):
    weights = Counter({q: len(arms) for q, arms in rich_groups(axis).items()})
    thin_hits = tuple(q for i in t if (q := thin_hit(axis, i)) is not None)
    if len(thin_hits)+len(r) < 2:
        return 0
    weights.update(thin_hits)
    special, ordinary = [], []
    for q, weight in weights.items():
        pool = special if anchored(*point_roles.get(q, ((), ()))) else ordinary
        pool.append(weight)
    special.sort(reverse=True)
    ordinary.sort(reverse=True)
    cap = 1 if anchored(r, t) else 2
    return len(r)+max(sum(special[:k])+sum(ordinary[:4-k]) for k in range(min(cap, len(special))+1))


def sparse_raw_pairs(exterior, point_roles, hubs):
    ordinary_hubs = tuple(p for p in hubs if p != ORIGIN)
    thin_to_rich = {i: frozenset(q for j in RICH if (q := finite_hit(LINES[i], LINES[j])) is not None
                                 and len(point_roles[q][0]) == 1) for i in THIN_IDS}
    thin_and_rich = {p: ts for p, (rs, ts) in point_roles.items() if rs and ts}

    origin_axes = {cross(ORIGIN, p) for p in ordinary_hubs} - OLD_AXES
    for axis in origin_axes:
        for e in exterior:
            yield axis, e

    for p, q in combinations(ordinary_hubs, 2):
        axis = cross(p, q)
        if axis in OLD_AXES or not side(axis, ORIGIN):
            continue
        arms = set().union(*(thin_and_rich.get(v, ()) for v in rich_groups(axis)))
        for i, j in combinations(arms, 2):
            e = finite_hit(LINES[i], LINES[j])
            if e in exterior and not exterior[e][0]:
                yield axis, e
        for i in arms:
            for j in RICH:
                e = finite_hit(LINES[i], LINES[j])
                if e in exterior:
                    r, t = exterior[e]
                    if len(r) == len(t) == 1:
                        yield axis, e

    for e, (r, t) in exterior.items():
        crosses = set().union(*(thin_to_rich[i] for i in t)) - {e}
        for q in crosses:
            yield cross(ORIGIN, q), e
        if len(r)+len(t) >= 3:
            for p in ordinary_hubs:
                for q in crosses:
                    yield cross(p, q), e
        if len(r) == 1 and len(t) == 3:
            for a, b in combinations(t, 2):
                for p in thin_to_rich[a]-{e}:
                    for q in thin_to_rich[b]-{e}:
                        if p != q:
                            yield cross(p, q), e


def candidate_pairs(point_roles):
    exterior = {p: (r, t) for p, (r, t) in point_roles.items()
                if len(r) <= 1 and len(r)+len(t) >= 2}
    hubs = tuple(sorted(p for p, (r, _) in point_roles.items() if len(r) >= 2))
    seen = set()
    for i in THIN_IDS:
        axis = LINES[i]
        for e, (r, t) in exterior.items():
            if side(axis, e):
                upper = geometry_upper(axis, r, t, point_roles)
                if upper >= 7:
                    yield i, axis, e, r, t, upper

    for axis, e in sparse_raw_pairs(exterior, point_roles, hubs):
        if axis is None or axis in OLD_AXES or (axis, e) in seen:
            continue
        seen.add((axis, e))
        if not side(axis, e):
            continue
        r, t = exterior[e]
        upper = geometry_upper(axis, r, t, point_roles)
        if upper >= 8:
            yield None, axis, e, r, t, upper


def interleaved_masks(deletions):
    """For each point put its possible deletion classes in one consecutive block."""
    width = len(deletions)
    hard_all = 0
    masks = {(i, new): 0 for i in range(len(LINES)) for new in (1, 2)}
    for j, (_, _, hard, rows) in enumerate(deletions):
        hard_all |= sum(1 << (p*width+j) for p in range(len(OLD)) if hard & (1 << p))
        for role, mask in possible_old_masks(rows, hard).items():
            masks[role] |= sum(1 << (p*width+j) for p in range(len(OLD)) if mask & (1 << p))
    return hard_all, masks


def physical_layouts(axis, rich, thin, masks, point_roles, minimum):
    grouped = rich_groups(axis)
    thin_arms = {q: i for i in thin if (q := thin_hit(axis, i)) is not None}
    entries = []
    for q in grouped.keys() | thin_arms.keys():
        lines = grouped.get(q, set())
        cross_on_thin = q in thin_arms
        cover = 0
        for i in lines:
            cover |= masks[i, 2 if i in rich else 1]
        if cross_on_thin:
            cover |= masks[thin_arms[q], 2]
        entries.append((len(lines)+cross_on_thin, q, anchored(*point_roles.get(q, ((), ()))), cover))
    entries.sort(reverse=True)

    def visit(start, chosen, weight, capacity, cover):
        if weight >= minimum:
            yield chosen, weight, cover
        free = 4-len(chosen)
        if not free:
            return
        for i in range(start, len(entries)):
            if weight+sum(x[0] for x in entries[i:i+free]) < minimum:
                break
            increment, q, special, contribution = entries[i]
            if special <= capacity:
                yield from visit(i+1, (*chosen, q), weight+increment, capacity-special, cover | contribution)

    yield from visit(0, (), 0, 1 if anchored(rich, thin) else 2, 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-original", action="store_true", help="retain all 21 original points")
    args = parser.parse_args()
    points, rich, thin = incidence()
    point_roles = dict(zip(points, zip(rich, thin)))
    pairs = tuple(candidate_pairs(point_roles))
    print("geometry candidates", sorted(Counter((i is not None, upper) for i, _, _, _, _, upper in pairs).items()), flush=True)
    axis_rows = {axis: tuple(side(axis, p) for p in OLD) for axis in sorted({row[1] for row in pairs})}
    counts = Counter()
    deletions = []
    for dead in ([()] if args.all_original else deletion_orbits()):
        old = tuple(p for j, p in enumerate(OLD) if j not in dead)
        hard, _ = pivot_profile(dead)
        rows = {i: (tuple(j for j in order if j not in dead), BASE[i]-sum(OLD_SIGNS[j][i] for j in dead))
                for i, order in enumerate(ON)}
        deletions.append((dead, old, hard, rows))
    all_hard, masks = interleaved_masks(deletions)
    width = len(deletions)
    every_deletion = (1 << width)-1
    targets = min(population(hard)+5 for _, _, hard, _ in deletions)
    for i, axis, e, rich, thin, upper in pairs:
        # Original thin axes have capacity at most four, other axes at most two.
        need = (targets - (4 if i is not None else 2) + 1)//2
        if upper < need:
            continue
        row = axis_rows[axis]
        on_axis = tuple(j for j, sign in enumerate(row) if not sign)
        score = sum(row)+side(axis, e)
        direct = sum(every_deletion << (p*width) for p in on_axis)
        for line in rich:
            direct |= masks[line, 1]
        for fixed, weight, cover in physical_layouts(axis, rich, thin, masks, point_roles,
                                                     need-len(rich)):
            counts["geometric layouts", len(fixed)] += 1
            missing = all_hard & ~(direct | cover)
            eligible = every_deletion
            while missing and eligible:
                eligible &= ~missing
                missing >>= width
            while eligible:
                bit = eligible & -eligible
                eligible ^= bit
                dead, old, hard, _ = deletions[bit.bit_length()-1]
                surviving_on = tuple(j for j in on_axis if j not in dead)
                d = abs(score-sum(row[j] for j in dead))
                if d < 2:
                    continue
                cap = max(population(m)+v for m, v in axis_options(surviving_on, hard, d, 4))
                if 2*(weight+len(rich))+cap < population(hard)+5:
                    continue
                moving = 4-len(fixed)
                base = old + (e,) + fixed
                counts["hard-pivot layouts", moving] += 1
                if moving:
                    witness = insert(base, axis, moving, 2)
                    assert witness is None, (dead, e, axis, fixed, witness)
                else:
                    assert not fixed_lines_pass(base, 2), (dead, e, axis, fixed)
    print(sorted(counts.items()))
    print("successful configurations 0")


if __name__ == "__main__":
    main()
