"""Two selected nonrich four-point axes share an addition; one selected triple crosses both."""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations

from audit_low_usefulness import LINES, OLD, OLD_SET, RICH, bits, min_balance
from collinear_insert15 import insert
from four_triples import cross, dot
from mixed_axis_sweep15 import may_pass
from sixteen_disjoint_rich_four15 import rows_with_single_old
from sixteen_four_one_short15 import short_three
from sixteen_general_bound15 import deletion_rows, hard_with_origin
from sixteen_rich_triples15 import rich_role_records
from sixteen_slim_minimum15 import deletion_orbits
from twenty_hubs15 import catalogue
from two_carrier_insert15 import two_carriers

ORIGIN = (0, 0, 1)
HUBS = frozenset(catalogue()[21:])
RICH_LINES = frozenset(LINES[i] for i in RICH)
THIN = frozenset(LINES) - RICH_LINES
HUB_AXES = {cross(p, h) for p in OLD for h in HUBS} - RICH_LINES
DELETIONS = tuple(deletion_orbits())
FULL = (1 << len(DELETIONS)) - 1


def sign(l, p):
    value = dot(l, p)
    return (value > 0) - (value < 0)


@lru_cache(262144)
def degree(p):
    return sum(not dot(l, p) for l in RICH_LINES)


@lru_cache(131072)
def meet(a, b):
    p = cross(a, b)
    return p if p and p[2] and p not in OLD_SET else None


@lru_cache(None)
def hits(l):
    return frozenset(p for other in RICH_LINES if other != l and (p := meet(l, other)))


@lru_cache(None)
def hubs(l):
    return hits(l) & HUBS


@lru_cache(None)
def incidence_counts(roles, special, targets, origin):
    dp = {(0, 0, False): 0}
    for row in roles:
        new = {}
        for r, triple, center, covers in row:
            for (used, trip, covered_origin), value in dp.items():
                if used + r > 13 + origin or trip + triple > 1:
                    continue
                key = used + r, trip + triple, covered_origin or center
                new[key] = max(new.get(key, -1), value + covers)
        dp = new
    return {
        (used, trip)
        for (used, trip, center), n in dp.items()
        if n + special[trip][int(origin and not center)] >= targets
    }


def deletion_masks():
    by_size = defaultdict(int)
    for j, d in enumerate(DELETIONS):
        hard, original = deletion_rows(d)
        for origin in (False, True):
            if origin:
                hard = hard_with_origin(original, ((1 << 21) - 1) ^ bits(d))
            rows = rows_with_single_old(d, original)
            roles = []
            for _, options in rich_role_records(rows, hard, origin):
                scores = {}
                for r, t, c, m, n in options:
                    scores[r, t, c] = max(scores.get((r, t, c), -1), m.bit_count() + n)
                roles.append(tuple((*key, v) for key, v in sorted(scores.items())))
            slim = short_three(rows, hard, origin)
            capacity = max((m.bit_count() + n for m, n, _ in slim), default=-100)
            # Each short four-axis has two end slots. When one takes the
            # origin, that slot cannot be counted a second time.
            extra = ((4 + capacity, 3 + capacity), (4, 3))
            for used, rich in incidence_counts(
                tuple(roles), extra, hard.bit_count() + 8 - origin, origin
            ):
                assert used >= (13 if rich else 10)
                for total in range(used, 18):
                    by_size[origin, rich, total] |= 1 << j
    return by_size


def upper(axes, fixed, origin):
    u, v, r = axes
    a, b, x = fixed
    if len(set(fixed)) != 3 or None in fixed:
        return -1
    groups = (hits(u) - {a, x}, hits(v) - {b, x}, hits(r) - {a, b})
    if origin:
        if ORIGIN not in fixed and not any(ORIGIN in group for group in groups):
            return -1
    else:
        if ORIGIN in fixed:
            return -1
        groups = tuple(g - {ORIGIN} for g in groups)
    # A slider on a rich ray has degree one, even away from its rich intersections.
    best = sum(degree(p) for p in fixed)
    for n, group, axis in zip((2, 2, 1), groups, axes):
        values = sorted(
            [degree(p) for p in group] + [int(axis in RICH_LINES)] * n, reverse=True
        )
        best += sum(values[:n])
    return best


def rich_shapes(origin, rays):
    double = sorted(l for l in HUB_AXES if len(hubs(l)) == 2)
    other = HUB_AXES - set(double)
    choices = list(combinations(double, 2))
    if origin:
        choices.extend((u, v) for u in double for v in other)
    for u, v in choices:
        x = meet(u, v)
        union = hubs(u) | hubs(v)
        if not x or len(union) + 1 < 5 - origin or (not origin and ORIGIN in union):
            continue
        for r in rays:
            if origin and ORIGIN not in union and dot(r, ORIGIN):
                continue
            fixed = meet(u, r), meet(v, r), x
            if upper((u, v, r), fixed, origin) >= 13:
                yield (u, v, r), fixed


def thin_shapes(origin, rays):
    base_axes = HUB_AXES | THIN
    for r in rays:
        outside_cap = 1 + bool(hubs(r))
        known = base_axes | ({cross(p, a) for a in hits(r) for p in OLD} - RICH_LINES)
        by_cap = defaultdict(set)
        by_hit = defaultdict(set)
        options = {}
        for u in known:
            a = meet(u, r)
            if not a or (not origin and a == ORIGIN):
                continue
            group = hits(u) - {a}
            if not origin:
                group = group - {ORIGIN}
            cap = degree(a) + sum(sorted((degree(p) for p in group), reverse=True)[:2])
            options[u] = a, cap
            by_cap[cap].add(u)
            for h in hits(u):
                by_hit[h].add(u)
        for u, (a, cap) in options.items():
            if origin and dot(u, ORIGIN):
                continue
            rich_meets = None
            for vcap, bucket in by_cap.items():
                need = 10 - cap - vcap - outside_cap
                if need > 2 + origin:
                    continue
                if need > 0:
                    if rich_meets is None:
                        rich_meets = set().union(*(by_hit[h] for h in hits(u)))
                    eligible = rich_meets & bucket
                else:
                    eligible = bucket
                for v in eligible:
                    if (not origin or not dot(v, ORIGIN)) and v <= u:
                        continue
                    x = meet(u, v)
                    if not x or degree(x) < need:
                        continue
                    fixed = a, options[v][0], x
                    if upper((u, v, r), fixed, origin) >= 10:
                        yield (u, v, r), fixed
        # V is fixed only after X becomes an intersection of U and a rich
        # line. Then V has no occupied hub and B is off all rich lines.
        for u, (a, cap) in options.items():
            if cap + outside_cap + 3 < 10 or (origin and dot(u, ORIGIN)):
                continue
            for x in hits(u) - {a}:
                if degree(x) != 1:
                    continue
                for old in OLD:
                    v = cross(x, old)
                    if v in known or v in RICH_LINES:
                        continue
                    b = meet(v, r)
                    if (
                        b
                        and not degree(b)
                        and upper((u, v, r), (a, b, x), origin) >= 10
                    ):
                        yield (u, v, r), (a, b, x)


@lru_cache(16384)
def options(line, blocked, count, origin):
    pool = hits(line) - set(blocked)
    if not origin:
        pool = pool - {ORIGIN}
    result = []
    for i in range(count + 1):
        for fixed in combinations(sorted(pool), i):
            free = count - i
            cap = sum(degree(p) for p in fixed) + free * (line in RICH_LINES)
            result.append((cap, fixed, (line,) * free))
    return sorted(result, reverse=True)


def layouts(axes, fixed, origin, minimum):
    u, v, r = axes
    a, b, x = fixed
    groups = (
        options(u, (a, x), 2, origin),
        options(v, (b, x), 2, origin),
        options(r, (a, b), 1, origin),
    )

    def visit(j, total, points, free):
        if j == len(groups):
            if (ORIGIN in points) == origin:
                yield points, free, total
            return
        rest = sum(g[0][0] for g in groups[j + 1 :])
        for value, more, movers in groups[j]:
            if total + value + rest < minimum:
                break
            yield from visit(j + 1, total + value, points + more, free + movers)

    yield from visit(0, sum(degree(p) for p in fixed), fixed, ())


REMOVED = tuple(
    sum(1 << j for j, d in enumerate(DELETIONS) if i in d) for i in range(21)
)


@lru_cache(4096)
def removal_counts(mask):
    distribution = [FULL] + [0] * 5
    while mask:
        bit = mask & -mask
        mask ^= bit
        removed = REMOVED[bit.bit_length() - 1]
        for j in range(5, -1, -1):
            distribution[j] = (distribution[j] & ~removed) | (
                (distribution[j - 1] & removed) if j else 0
            )
    return distribution


@lru_cache(32768)
def original_scores(line):
    values = tuple(sign(line, p) for p in OLD)
    pos = bits(i for i, s in enumerate(values) if s == 1)
    on = bits(i for i, s in enumerate(values) if not s)
    result = {}
    for n, mask in enumerate(removal_counts(on)):
        if mask:
            for j, subset in enumerate(removal_counts(pos)):
                counted = mask & subset
                if counted:
                    result[on.bit_count() - n, sum(values) + 5 - n - 2 * j] = counted
    return result


@lru_cache(131072)
def valid(line, shift, free, new):
    result = 0
    for (old, score), mask in original_scores(line).items():
        if new:
            if old + new >= 5 and any(
                3 <= abs(score + shift + z) < old + new - 1
                for z in range(-free, free + 1, 2)
            ):
                result |= mask
        elif old < 2 or abs(score + shift) + free >= 3:
            result |= mask
    return result


@lru_cache(None)
def signs(p):
    return tuple(sign(l, p) for l in LINES)


LINE_ORDER = sorted(
    range(len(LINES)), key=lambda j: abs(sum(sign(LINES[j], p) for p in OLD))
)


def candidate_deletions(axes, points, movers, allowed):
    for line, n in zip(axes, (4, 4, 3)):
        allowed &= valid(
            line, sum(sign(line, p) for p in points), sum(k != line for k in movers), n
        )
        if not allowed:
            return 0
    rows = tuple(signs(p) for p in points)
    for j in LINE_ORDER:
        allowed &= valid(LINES[j], sum(row[j] for row in rows), len(movers), 0)
        if not allowed:
            break
    return allowed


def check(axes, points, movers, allowed, counts):
    allowed = candidate_deletions(axes, points, movers, allowed)
    while allowed:
        bit = allowed & -allowed
        allowed ^= bit
        d = DELETIONS[bit.bit_length() - 1]
        counts["pass old lines", len(movers)] += 1
        base = tuple(p for j, p in enumerate(OLD) if j not in d) + points
        if not movers:
            assert min_balance(base) <= 2, (d, base)
        elif len(set(movers)) == 1:
            assert insert(base, movers[0], len(movers), 3) is None, (d, base, movers)
        else:
            assert len(movers) == 2
            if may_pass(base, movers[0], 0, *movers, minimum=3):
                assert two_carriers(base, *movers, 3) is None, (d, base, movers)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ray", choices=("rich", "thin"))
    parser.add_argument("--shards", type=int, default=1)
    parser.add_argument("--shard", type=int, default=0)
    args = parser.parse_args()
    if not 0 <= args.shard < args.shards:
        parser.error("use a zero-based shard index smaller than the shard count")
    by_size = deletion_masks()
    rich = args.ray == "rich"
    ray_set = sorted(RICH_LINES if rich else THIN)[args.shard :: args.shards]
    # The final undetermined-axis possibility for a thin ray needs the
    # origin and a second hub on V, another hub on R, and a single-rich B.
    assert not any(
        (b := meet(v, r)) and degree(b) == 1
        for v in HUB_AXES
        if ORIGIN in hubs(v) and len(hubs(v)) == 2
        for r in THIN
        if hubs(r)
    )
    counts = Counter()
    for origin in (False, True):
        for axes, fixed in (rich_shapes if rich else thin_shapes)(origin, ray_set):
            counts["carriers", int(origin)] += 1
            for points, movers, total in layouts(
                axes, fixed, origin, 13 if rich else 10
            ):
                counts["layouts", len(movers)] += 1
                allowed = by_size[origin, rich, total]
                if allowed:
                    check(axes, points, movers, allowed, counts)
    print(
        args.ray,
        "shard",
        args.shard,
        "of",
        args.shards,
        sorted(counts.items()),
        "feasible 0",
        flush=True,
    )


if __name__ == "__main__":
    main()
