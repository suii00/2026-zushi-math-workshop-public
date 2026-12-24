"""One rich and one nonrich shared four-axis, with one selected thin triple."""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product

from audit_low_usefulness import LINES, OLD, OLD_SET, RICH, bits, cross, population, side, signs
from collinear_insert15 import insert
from mixed_axis_sweep15 import may_pass
from seven_general15 import samples_on_line
from sixteen_disjoint_four_census15 import auxiliary_roles
from sixteen_disjoint_rich_four15 import rich_four_roles, rich_four_states, rows_with_single_old
from sixteen_four_one_short15 import short_three
from sixteen_general_bound15 import ORIGIN, deletion_rows, hard_with_origin, pivot_masks
from sixteen_five_four_sparse15 import fixed_lines_pass
from sixteen_slim_minimum15 import deletion_orbits


THIN = tuple(i for i in range(len(LINES)) if i not in RICH)
RICH_LINES = frozenset(LINES[i] for i in RICH)


@lru_cache(maxsize=240000)
def finite(first, second):
    p = cross(first, second)
    return p if p is not None and p[2] and p not in OLD_SET else None


@lru_cache(maxsize=140000)
def rich_at(p):
    return frozenset(i for i in RICH if not side(LINES[i], p))


def rich_count(p):
    return len(rich_at(p))


@lru_cache(maxsize=8000)
def rich_points(line):
    points = {p for i in RICH if (p := finite(line, LINES[i])) is not None and p != ORIGIN}
    return tuple(sorted(((rich_count(p), p) for p in points), reverse=True))


def rich_budget(lines, fixed, origin):
    if ORIGIN in fixed:
        if not origin:
            return 0
    elif origin:
        fixed = (*fixed, ORIGIN)
    total = sum(map(rich_count, fixed))
    for line, size in zip(lines, (4, 4, 3)):
        free = size - sum(not side(line, p) for p in fixed)
        weights = [w for w, p in rich_points(line) if p not in fixed][:free]
        total += sum(weights) + (free-len(weights))*int(line in RICH_LINES)
    return total


def sparse_carriers():
    hubs = {p for i, j in combinations(RICH, 2) if (p := finite(LINES[i], LINES[j])) is not None}
    assert all(side(LINES[i], ORIGIN) and sum(not side(LINES[i], p) for p in hubs) <= 1 for i in THIN)
    axes = {cross(q, p) for q in OLD for p in hubs}
    for axis in sorted(axes):
        on = tuple(i for i, p in enumerate(OLD) if not side(axis, p))
        if len(on) == 1:
            assert sum(not side(axis, p) for p in hubs) <= 2
            yield axis, on


def geometric_catalogue(minimum):
    carriers = tuple((LINES[i], i, ()) for i in THIN) + tuple((line, None, on) for line, on in sparse_carriers())
    for u in RICH:
        first = LINES[u]
        rays = tuple((r, a) for r in THIN if (a := finite(first, LINES[r])) is not None)
        for second, v, on in carriers:
            x = finite(first, second)
            if x is None:
                continue
            origins = (False, True) if not side(first, ORIGIN) or not side(second, ORIGIN) else (False,)
            for r, a in rays:
                b = finite(second, LINES[r])
                if b is None or b == x or b == a or x == a:
                    continue
                base = (x, a, b)
                lines = (first, second, LINES[r])
                for origin in origins:
                    budget = rich_budget(lines, base, origin)
                    if budget >= minimum:
                        fixed = tuple(sorted(set(base) | ({ORIGIN} if origin else set())))
                        yield (origin, budget, u, v, on, second, r, fixed)


def hub_free_carriers():
    """The origin uses U and all four places on V must meet rich lines."""
    for r in THIN:
        ray = LINES[r]
        for weight, b in rich_points(ray):
            if weight != 1:
                continue
            for j, p in enumerate(OLD):
                short = cross(p, b)
                if not side(short, ORIGIN) or sum(not side(short, q) for q in OLD) != 1:
                    continue
                if any(weight >= 2 for weight, _ in rich_points(short)):
                    continue
                for u in RICH:
                    first = LINES[u]
                    if side(first, ORIGIN):
                        continue
                    x, a = finite(first, short), finite(first, ray)
                    fixed = (x, a, b, ORIGIN)
                    if None in fixed or len(set(fixed)) != len(fixed):
                        continue
                    budget = rich_budget((first, short, ray), (x,a,b), True)
                    if budget >= 12:
                        yield True, budget, u, None, (j,), short, r, tuple(sorted(fixed))


def combined_states(roles, origin):
    dp = {(0, 0, False): 0}
    for _, options in roles:
        weights = {}
        for add, four, own, old, new in options:
            key = add, four, own
            weights[key] = max(weights.get(key, -1), population(old)+new)
        after = {}
        for (i, f, center), score in dp.items():
            for (r, t, o), gain in weights.items():
                if i+r <= 13+origin and f+t <= 1:
                    key = i+r, f+t, center or o
                    after[key] = max(after.get(key, -1), score+gain)
        dp = after
    return dp


def minimum_accounts(dead, hard, rows, origin):
    ray = short_three(rows, hard, origin)
    ray_max = max((population(m)+n for m, n, _ in ray), default=-100)
    if ray_max < 0:
        return ()
    rich = tuple(rich_four_roles(rows, hard, origin))
    dp = combined_states(rich, origin)
    result = []
    for kind, choices in enumerate(auxiliary_roles(rows, hard, origin)):
        both = max((population(m)+n for m, n, _ in choices), default=-100)
        with_center = max((population(m)+n for m, n, own in choices if own), default=-100)
        for (inc, four, owner), value in dp.items():
            if four and inc <= 12+kind+origin:
                extra = both if owner or not origin else with_center
                if value+extra+ray_max >= population(hard)+8-origin:
                    result.append((kind, inc))
                    assert inc >= 12, (dead, origin, kind, inc)
    return tuple(result)


def choose_slots(axis, size, fixed):
    values = tuple((w, q) for w, q in rich_points(axis) if q not in fixed)
    fallback = int(axis in RICH_LINES)
    free = size - sum(not side(axis, p) for p in fixed)
    for n in range(free+1):
        for subset in combinations(values, n):
            yield tuple(q for _, q in subset), free-n, sum(w for w, _ in subset)+(free-n)*fallback


def layouts(shape):
    origin, budget, u, v, on, second, r, fixed = shape
    axes = LINES[u], second, LINES[r]
    current = sum(map(rich_count, fixed))
    options = tuple(tuple(choose_slots(axis, size, fixed)) for axis, size in zip(axes, (4, 4, 3)))
    maxima = tuple(max(x[2] for x in a) for a in options)
    limit = 12-current
    slack = sum(maxima)-limit
    options = tuple(tuple(row for row in a if row[2] >= best-slack) for a, best in zip(options, maxima))
    for a, na, wa in options[0]:
        if wa+maxima[1]+maxima[2] < limit:
            continue
        for b, nb, wb in options[1]:
            if wa+wb+maxima[2] < limit:
                continue
            for c, nc, wc in options[2]:
                if wa+wb+wc >= limit:
                    moving = (axes[0],)*na + (axes[1],)*nb + (axes[2],)*nc
                    assert len(moving) <= 3
                    yield tuple(sorted((*fixed, *a, *b, *c))), moving


def external_frontier(four, three, exact):
    frontier = {}
    for (m, n, center), (h, q, anchor) in product(four, three):
        owner = center or anchor
        if exact:
            cover = available = m | h
            while True:
                key = cover, owner
                frontier[key] = max(frontier.get(key, -1), n+q)
                if not cover:
                    break
                cover = (cover-1) & available
        else:
            for size in range(population(m)+population(h)+1):
                key = size, owner
                frontier[key] = max(frontier.get(key, -1), n+q)
    return frontier


def admission(roles, hard, origin, external, exact):
    cap = 13+origin
    counts = defaultdict(set)
    states = rich_four_states(roles, hard, origin, exact, extra_old=5, cap=cap, max_four=1)
    for (inc, fours, center, mask), fresh in states.items():
        if fours != 1:
            continue
        need = hard & ~mask if exact else population(hard)-mask
        for k, frontier in enumerate(external):
            if inc > 12+k+origin:
                continue
            n = frontier.get((need, True), -1)
            if center or not origin:
                n = max(n, frontier.get((need, False), -1))
            if n >= 0 and n+fresh >= 8-origin:
                counts[k, inc].add((need, max(0, 8-origin-fresh), center))
    return counts


def deletion_cases(dead):
    ordinary_hard, ordinary_rows = deletion_rows(dead)
    rows = rows_with_single_old(dead, ordinary_rows)
    for origin in (False, True):
        hard = (hard_with_origin(ordinary_rows, ((1<<21)-1)^bits(dead)) if origin else ordinary_hard)
        rich = tuple(rich_four_roles(rows, hard, origin))
        thin, sparse = auxiliary_roles(rows, hard, origin)
        rays = short_three(rows, hard, origin)
        coarse = tuple(external_frontier(roles, rays, False) for roles in (thin, sparse))
        if not admission(rich, hard, origin, coarse, False):
            continue
        exact = tuple(external_frontier(roles, rays, True) for roles in (thin, sparse))
        for (kind, inc), requirements in admission(rich, hard, origin, exact, True).items():
            yield origin, hard, rows, rich, kind, inc, requirements


def deletion_records():
    records = []
    for dead in deletion_orbits():
        ordinary_hard, ordinary_rows = deletion_rows(dead)
        rows = rows_with_single_old(dead, ordinary_rows)
        old = tuple(p for i, p in enumerate(OLD) if i not in dead)
        for origin in (False, True):
            hard = (hard_with_origin(ordinary_rows, ((1 << len(OLD))-1)^bits(dead))
                    if origin else ordinary_hard)
            accounts = minimum_accounts(dead, hard, rows, origin)
            if accounts:
                records.append((dead, old, hard, rows, origin, accounts))
    return records


def bitsets(records):
    width = len(records)
    hard_all = 0
    roles = defaultdict(int)
    admitted = defaultdict(int)
    sgn = defaultdict(int)
    occupancy = defaultdict(int)
    for j, (_, _, hard, rows, origin, accounts) in enumerate(records):
        hard_all |= sum(1 << (i*width+j) for i in range(len(OLD)) if hard & (1 << i))
        for kind, minimum in accounts:
            for cap in range(minimum, 14+origin):
                admitted[origin, kind, cap] |= 1 << j
        for i, (order, score) in rows.items():
            occupancy[i, len(order), score] |= 1 << j
            if len(order) >= 2:
                sgn[i, score] |= 1 << j
            relevant = bits(j for j, p in enumerate(order) if hard & (1 << p))
            if not relevant:
                continue
            for n in ((1, 2, 4) if i in RICH else (3, 4)):
                allowed = 0
                for m, _ in pivot_masks(len(order), relevant, score, n):
                    allowed |= m
                roles[i, n] |= sum(1 << (p*width+j) for k, p in enumerate(order) if allowed & (1 << k))
    return hard_all, roles, admitted, sgn, occupancy


def record_cover(u, v, old_ids, r, fixed, roles, width):
    found = Counter(i for p in fixed for i in rich_at(p) if i != u)
    cover = roles[u, 4] | roles[r, 3]
    if v is None:
        every = (1 << width)-1
        cover |= sum(every << (i*width) for i in old_ids)
    else:
        cover |= roles[v, 4]
    for i, n in found.items():
        if n <= 2:
            cover |= roles[i, n]
    return cover


@lru_cache(maxsize=7000)
def sparse_row(axis):
    row = tuple(side(axis, p) for p in OLD)
    return row, sum(row)


def active_lines(shape, fixed, moving, dead, rows):
    origin, budget, u, v, on, second, r, _ = shape
    if r not in rows or len(rows[r][0]) != 2 or u not in rows:
        return False
    if v is None:
        if on[0] in dead:
            return False
        row, base = sparse_row(second)
        other = 1, base-sum(row[i] for i in dead)
    else:
        if v not in rows:
            return False
        order, score = rows[v]
        other = len(order), score
    first_order, first_score = rows[u]
    selected = ((LINES[u], len(first_order), first_score, 4),
                (second, *other, 4), (LINES[r], 2, rows[r][1], 3))
    for axis, kept, score, new in selected:
        adjustable = len(moving)-moving.count(axis)
        score += sum(side(axis, p) for p in fixed)
        if not any(3 <= abs(score+2*i-adjustable) < kept+new-1 for i in range(adjustable+1)):
            return False
    return True


def excludes_completion(base, moving):
    if not fixed_lines_pass(base, 3-len(moving)):
        return True
    if not moving:
        return False
    axes = Counter(moving).most_common()
    if len(axes) == 1:
        if insert(base, axes[0][0], len(moving), 3) is None:
            return True
        if len(moving) == 1:
            axis = moving[0]
            return all(p in OLD_SET or p in base or not fixed_lines_pass(base+(p,), 3)
                       for p in samples_on_line(axis, tuple(sorted(set(OLD) | set(base)))))
        return False
    line, quantity = axes[0]
    other = tuple(axis for axis, n in axes[1:] for _ in range(n))
    if len(other) <= 2:
        return not may_pass(base, line, quantity, other[0], other[1] if len(other) > 1 else None)
    return False


def verify_geometry(interval=None):
    records = deletion_records()
    print("coarse deletion cases with minimum incidence at least twelve", len(records), flush=True)
    hard_all, roles, admitted, sgn, occupancy = bitsets(records)
    bad = {
        moving: tuple({shift: sum(sgn[i, d] for d in range(-shift-2+moving, -shift+3-moving))
                       for shift in range(-8, 9)} for i in range(len(LINES)))
        for moving in range(3)
    }
    width = len(records)
    counts = Counter()
    unresolved = set()
    old_groups = defaultdict(list)
    for (i, kept, score), mask in occupancy.items():
        old_groups[i].append((kept, score, mask))

    @lru_cache(maxsize=8000)
    def sparse_groups(axis, old_id):
        row, total = sparse_row(axis)
        result = defaultdict(int)
        for j, (dead, *_rest) in enumerate(records):
            if old_id not in dead:
                result[total-sum(row[i] for i in dead)] |= 1 << j
        return tuple((1, score, mask) for score, mask in result.items())

    @lru_cache(maxsize=70000)
    def active_mask(axis, indexed, old_id, r, movable, shift):
        groups = sparse_groups(axis, old_id) if indexed is None else old_groups[indexed]
        result = 0
        for kept, score, mask in groups:
            if r == 3 and kept != 2:
                continue
            if any(3 <= abs(score+shift+2*i-movable) < kept+r-1 for i in range(movable+1)):
                result |= mask
        return result

    shapes = set(geometric_catalogue(12)) | set(hub_free_carriers())
    print("geometric shapes", sorted(Counter((s[0], s[1], s[3] is None) for s in shapes).items()), flush=True)
    if interval is not None:
        first, last = interval
        assert 1 <= first <= last <= len(shapes)
        print("covered shape interval", first, last, flush=True)
    for position, shape in enumerate(sorted(shapes, key=str), 1):
        if interval is not None and not interval[0] <= position <= interval[1]:
            continue
        origin, budget, u, v, on, second, r, _ = shape
        for fixed, moving in layouts(shape):
            actual = sum(map(rich_count, fixed)) + moving.count(LINES[u])
            eligible = admitted[origin, int(v is None), actual]
            if not eligible:
                continue
            counts["geometric layouts", len(moving)] += 1
            cover = record_cover(u, v, on, r, fixed, roles, width)
            missing = hard_all & ~cover
            while missing and eligible:
                eligible &= ~missing
                missing >>= width
            if eligible:
                selected = ((LINES[u], u, None, 4), (second, v, on[0] if on else None, 4),
                            (LINES[r], r, None, 3))
                for axis, indexed, old_id, n in selected:
                    shift = sum(side(axis, p) for p in fixed)
                    eligible &= active_mask(axis, indexed, old_id, n, len(moving)-moving.count(axis), shift)
                    if not eligible:
                        break
            counts["located layouts", len(moving)] += population(eligible)
            if eligible and len(moving) in bad:
                shifts = tuple(map(sum, zip(*(signs(p) for p in fixed))))
                for options, shift in zip(bad[len(moving)], shifts):
                    eligible &= ~options[shift]
                    if not eligible:
                        break
            while eligible:
                bit = eligible & -eligible
                eligible ^= bit
                dead, old, _, rows, _, _ = records[bit.bit_length()-1]
                assert active_lines(shape, fixed, moving, dead, rows)
                if not excludes_completion(old+fixed, moving):
                    unresolved.add((dead, shape, fixed, moving))
        if position % 500 == 0:
            print("geometric shapes checked", position, "unresolved", len(unresolved), flush=True)
    print("counts", sorted((key, n) for key, n in counts.items() if n))
    print("unresolved", len(unresolved))
    for row in sorted(unresolved, key=str)[:20]:
        print(row)
    assert not unresolved


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--geometry-only", type=int)
    parser.add_argument("--verify-geometry", action="store_true")
    parser.add_argument("--shapes", nargs=2, type=int, metavar=("FIRST", "LAST"),
                        help="check just this inclusive interval of geometric shapes")
    args = parser.parse_args()
    if args.geometry_only is not None:
        print("geometric budgets", sorted(Counter((o, v is None, budget)
              for o, budget, u, v, _, _, r, _ in geometric_catalogue(args.geometry_only)).items()))
        return
    if args.verify_geometry:
        verify_geometry(args.shapes)
        return
    counts = Counter()
    for i, dead in enumerate(deletion_orbits(), 1):
        for origin, hard, rows, rich, kind, inc, requirements in deletion_cases(dead):
            counts[origin, population(hard), kind, inc] += 1
        if i % 1500 == 0:
            print("deletions", i, "incidence profiles", sorted(counts.items()), flush=True)
    print("incidence profiles", sorted(counts.items()))


if __name__ == "__main__":
    main()
