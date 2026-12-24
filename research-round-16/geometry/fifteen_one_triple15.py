"""Nine additions with one selected triple and fifteen retained old points."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement

from audit_low_usefulness import BASE, LINES, OLD, OLD_SET, OLD_SIGNS, ON, RICH, bits, cross, meet, population, side
from collinear_insert15 import insert
from fifteen_general15 import crossing, deletions, first_old_lines, positions, retained_rows, smallest_off
from mixed_axis_sweep15 import may_pass
from seven_general15 import samples_on_line
from sixteen_disjoint_short_four15 import pair_positions
from sixteen_five_four_sparse15 import fixed_lines_pass
from sixteen_general_bound15 import CENTRAL, ORIGIN, before_origin
from two_carrier_insert15 import two_carriers


THIN = frozenset(range(len(LINES)))-frozenset(RICH)


@cache
def with_origin(size, relevant, score, occupancy, origin_side, rank):
    outside = 9-occupancy-bool(origin_side)
    floor = min((abs(score+origin_side+2*j-outside) for j in range(outside+1)
                 if abs(score+origin_side+2*j-outside) >= 3), default=24)
    total = size+occupancy
    eligible = {j for j in range(total) if abs(2*j+1-total) > floor}
    options = set()
    for new in combinations(range(total), occupancy):
        held = tuple(j for j in range(total) if j not in new)
        mask = bits(i for i, j in enumerate(held) if relevant & (1 << i) and j in eligible)
        nb = len(eligible.intersection(new))
        if origin_side:
            options.add((mask, nb, False))
            continue
        for j in new:
            if sum(i < j for i in held) == rank:
                options.add((mask, nb-(j in eligible), j in eligible))
    return tuple(sorted((m,n,o) for m,n,o in options if not any(
        not m & ~a and b >= n and c >= o and (a,b,c) != (m,n,o) for a,b,c in options)))


def original_rows(dead):
    return {i: (tuple(p for p in order if p not in dead), BASE[i]-sum(OLD_SIGNS[j][i] for j in dead))
            for i, order in enumerate(ON)}


def origin_hard(rows, dead):
    hard = ((1 << len(OLD))-1) ^ bits(dead)
    for i in RICH:
        order, score = rows[i]
        offset = side(LINES[i], ORIGIN)
        if offset:
            for n in (0, 1):
                remaining = 8-n
                floor = min((abs(score+offset+2*j-remaining) for j in range(remaining+1)
                             if abs(score+offset+2*j-remaining) >= 3), default=24)
                hard &= ~bits(p for j, p in enumerate(order)
                              if abs(2*j+1-len(order))+n > floor)
        else:
            floor = smallest_off(score, 1)
            hard &= ~bits(p for j,p in enumerate(order)
                          if abs(2*(j+int(not before_origin(p)))-len(order)) > floor)
    return hard


def rich_options(rows, hard, origin, allow_triple, require_origin_on=None):
    for i in RICH:
        order, score = rows[i]
        relevant = bits(j for j, p in enumerate(order) if hard & (1 << p))
        center = origin and i in CENTRAL
        anchored = i == require_origin_on
        opts = [] if anchored else [(int(center), 0, 0, 0)]
        for r in ((1, 2, 3) if allow_triple else (1, 2)):
            if len(order)+r < 5 or (r == 3 and origin and not center and require_origin_on is None):
                continue
            if origin:
                cells = with_origin(len(order), relevant, score, r, side(LINES[i], ORIGIN),
                                    sum(map(before_origin, order)))
            else:
                cells = tuple((m, n, False) for m, n in positions(len(order), relevant, score, r))
            for local, new, owner in cells:
                if anchored and (r != 3 or not owner):
                    continue
                if r == 3 and origin and not owner and require_origin_on is None:
                    continue
                if local or new or owner:
                    cover = bits(p for j, p in enumerate(order) if local & (1 << j))
                    opts.append((r, r, cover, new))
        if len(opts) > 1 or center or anchored:
            yield i, tuple(opts)


def thin_options(rows, hard):
    for i in THIN:
        order, score = rows[i]
        if len(order) != 2:
            continue
        relevant = bits(j for j, p in enumerate(order) if hard & (1 << p))
        opts = tuple((bits(p for j,p in enumerate(order) if mask & (1 << j)), new)
                     for mask,new in positions(2, relevant, score, 3) if mask or new)
        if opts:
            yield i, opts


def accounts(records, external, hard, origin, cap=None, count_triple=None):
    required = 9-origin
    if cap is None:
        cap = 16 if external else 18+origin
    if count_triple is None:
        count_triple = int(not external)
    masks = [0]*(len(records)+1)
    fresh = [0]*(len(records)+1)
    suffix_triple = [False]*(len(records)+1)
    external_new = {0: -1} if external else {0: 0}
    for _, choices in external:
        for m, n in choices:
            masks[-1] |= m
            fresh[-1] = max(fresh[-1], n)
            subset = m
            while True:
                external_new[subset] = max(external_new.get(subset, -1), n)
                if not subset:
                    break
                subset = (subset-1) & m
    for i in range(len(records)-1,-1,-1):
        masks[i] = masks[i+1]
        for _, _, m, _ in records[i][1]:
            masks[i] |= m
        fresh[i] = fresh[i+1]+max(n for _,_,_,n in records[i][1])
        suffix_triple[i] = suffix_triple[i+1] or any(r == 3 for _, r, _, _ in records[i][1])
    if hard & ~masks[0]:
        return ()

    totals = {(0,0):0}
    for _, opts in records:
        best = {}
        for cost, r, m, n in opts:
            key = cost, int(r == 3)
            best[key] = max(best.get(key,-1), population(m)+n)
        next_totals = {}
        for (used,t), value in totals.items():
            for (cost,more), gain in best.items():
                key = used+cost, t+more
                if key[0] <= cap and key[1] <= count_triple:
                    next_totals[key] = max(next_totals.get(key,-1), value+gain)
        totals = next_totals
    extra = max((population(m)+n for m,n in external_new.items()),default=0)
    if not any(t == count_triple and n+extra >= population(hard)+required
               for (_,t), n in totals.items()):
        return ()

    dp = {(0, 0, 0):0}
    for j, (_, opts) in enumerate(records):
        next_dp = {}
        for (used, triples, covered), new in dp.items():
            for cost, r, m, n in opts:
                t = triples+(r == 3)
                if t > count_triple or used+cost > cap or new+n+fresh[j+1] < required:
                    continue
                if t < count_triple and not suffix_triple[j+1]:
                    continue
                mask = covered | m
                if hard & ~(mask | masks[j+1]):
                    continue
                if external:
                    unsupplied = hard & ~(mask | (masks[j+1] & ~masks[-1]))
                    # A point also in the external union may still be picked
                    # up later by a rich line. Check the exact need at the end.
                    if j+1 == len(records) and external_new.get(unsupplied,-1) < required-new-n:
                        continue
                key = used+cost, t, mask
                next_dp[key] = max(next_dp.get(key,-1), new+n)
        dp = next_dp
    result = set()
    if not external:
        for (used, t, m), n in dp.items():
            if t == count_triple and m == hard and n >= required:
                result.add(used)
    else:
        for (used, _, m), n in dp.items():
            v = external_new.get(hard & ~m,-1)
            if v >= 0 and n+v >= required:
                result.add(used)
    return tuple(sorted(result))


def deletion_cases(dead):
    ordinary, _, full = retained_rows(dead)
    rows = original_rows(dead)
    for origin in (False, True):
        if origin and not any(len(rows[i][0]) == 2 and
                              len({before_origin(p) for p in rows[i][0]}) == 1 for i in CENTRAL):
            continue
        hard = origin_hard(rows, dead) if origin else ordinary
        # A rich triple can improve the per-incidence bound by at most one.
        if population(hard)+9 > 19+2*full+2*origin:
            continue
        opts = tuple(rich_options(rows, hard, origin, True))
        good = accounts(opts, (), hard, origin)
        if good:
            yield "rich", origin, hard, full, rows, opts, (), good
        if not origin and population(hard)+9 <= 18+2*full:
            external = tuple(thin_options(rows, hard))
            if external:
                opts = tuple(rich_options(rows, hard, False, False))
                good = accounts(opts, external, hard, False)
                if good:
                    yield "thin", False, hard, full, rows, opts, external, good


def support_vectors(records, external, hard, origin, allowed, need_triples=None,
                    accept_external=None):
    required = 9-origin
    if need_triples is None:
        need_triples = int(not external)
    by_missing = {}
    for i, choices in external:
        for m, n in choices:
            subset = m
            while True:
                maxima = by_missing.setdefault(subset, {})
                maxima[i] = max(maxima.get(i,-1), n)
                if not subset:
                    break
                subset = (subset-1) & m
    grouped = []
    for line, choices in records:
        by_occupancy = {}
        for cost,r,m,n in choices:
            by_occupancy.setdefault((cost,r), []).append((m,n))
        grouped.append((line, tuple((cost,r, tuple(roles)) for (cost,r),roles in by_occupancy.items())))
    future = [0]*(len(records)+1)
    max_new = [0]*(len(records)+1)
    max_cost = [0]*(len(records)+1)
    combined_gain = 0
    for _, opts in external:
        for m, n in opts:
            future[-1] |= m
            max_new[-1] = max(max_new[-1], n)
            combined_gain = max(combined_gain, m.bit_count()+n)
    gain = [{} for _ in range(len(records)+1)]
    gain[-1][0,0] = combined_gain
    bound_gain = need_triples >= 2 or accept_external is not None
    for j in reversed(range(len(records))):
        choices = records[j][1]
        future[j] = future[j+1]
        for _, _, m, _ in choices:
            future[j] |= m
        max_new[j] = max_new[j+1]+max(n for _,_,_,n in choices)
        max_cost[j] = max_cost[j+1]+max(cost for cost,_,_,_ in choices)
        if bound_gain:
            best = {}
            for cost,r,roles in grouped[j][1]:
                key = cost, r == 3
                value = max(m.bit_count()+n for m,n in roles)
                best[key] = max(best.get(key,-1), value)
            for (cost, triple), value in best.items():
                for (later, more), bonus in gain[j+1].items():
                    key = cost+later, triple+more
                    if key[0] <= allowed[-1] and key[1] <= need_triples:
                        gain[j][key] = max(gain[j].get(key,-1), value+bonus)
    found = set()

    def visit(j, used, t, frontier, support):
        if not any(used <= goal <= used+max_cost[j] for goal in allowed):
            return
        if bound_gain:
            upper = max(gain[j].get((goal-used, need_triples-t), -1) for goal in allowed)
            frontier = {m:n for m,n in frontier.items()
                        if (hard & ~m).bit_count()+max(0, required-n) <= upper}
            if not frontier:
                return
        if j == len(records):
            if t != need_triples:
                return
            if external:
                rich_mask = bits(line for line, _ in support) if accept_external else 0
                for mask, n in frontier.items():
                    for line, v in by_missing.get(hard & ~mask, {}).items():
                        if n+v >= required and (accept_external is None or
                                                 accept_external(line, used, rich_mask)):
                            rays = line if isinstance(line, tuple) else (line,)
                            found.add(tuple(sorted((*support, *((ray,3) for ray in rays)))))
            else:
                found.add(support)
            return
        line, choices = grouped[j]
        for cost, r, opts in choices:
            count = t+(r == 3)
            if count > need_triples:
                continue
            next_frontier = {}
            for mask,n in frontier.items():
                for m,v in opts:
                    target = mask | m
                    fresh = n+v
                    if not hard & ~(target | future[j+1]) and fresh+max_new[j+1] >= required:
                        next_frontier[target] = max(next_frontier.get(target,-1), fresh)
            if next_frontier:
                visit(j+1, used+cost, count, next_frontier, (*support,(line,r)) if r else support)

    visit(0, 0, 0, {0:0}, ())
    return found


@cache
def thin_hub(ray):
    points = {q for i,j in combinations(RICH,2) if (q := crossing(i,j)) is not None and not side(LINES[ray],q)}
    assert len(points) <= 1 and side(LINES[ray],ORIGIN)
    return next(iter(points), None)


def exact_triple(points, axis, incidental=False):
    on = sum(not side(axis, p) for p in points)
    if on > 3 or len(set(points)) != len(points):
        return False
    if incidental:
        return True
    external = {cross(p,q) for p,q in combinations(points,2) if side(axis,p) or side(axis,q)}
    return len(external) == len(points)*(len(points)-1)//2 - on*(on-1)//2


@cache
def geometries(support, origin, incidental=False):
    ray, = (i for i,r in support if r == 3)
    thin = ray in THIN
    hub = thin_hub(ray) if thin else None
    if thin and sum(r for _,r in support) == 19:
        if hub is None or sum(i != ray and not side(LINES[i], hub) for i, _ in support) < 2:
            return ()
    initial = ((ORIGIN,),) if origin else ((), (hub,)) if hub else ((),)
    result = set()
    for fixed in initial:
        residual = tuple((i,r-sum(not side(LINES[i], p) for p in fixed)) for i,r in support)
        if min(r for _,r in residual) < 0:
            continue
        n = 2*(9-len(fixed))-sum(r for _,r in residual)
        if n < 0:
            continue
        for moving in combinations_with_replacement(tuple(i for i,r in residual if r), n):
            addressed = [(i,r-moving.count(i)) for i,r in residual]
            if min(r for _,r in addressed) < 0:
                continue
            demand = tuple((i,r) for i,r in addressed if r)
            for pair in pair_positions(demand, frozenset((hub,)), crossing):
                fresh = (*fixed, *pair)
                assert len(fresh)+n == 9
                if exact_triple(fresh, LINES[ray], incidental):
                    result.add((tuple(sorted(fresh)), moving))
    return tuple(sorted(result))


def excludes(old, fixed, moving, ray, incidental=False):
    base = old + fixed
    if not fixed_lines_pass(base, 3-len(moving)):
        return True
    if not moving:
        return False
    axes = tuple(LINES[i] for i in moving)
    if len(axes) == 1:
        axis = axes[0]
        if insert(base, axis, 1, 3) is None:
            return True
        for p in samples_on_line(axis, tuple(sorted(set(OLD) | set(fixed)))):
            if p in OLD_SET or p in fixed or p == ORIGIN:
                continue
            if exact_triple((*fixed,p), ray, incidental) and fixed_lines_pass((*base,p), 3):
                return False
        return True
    assert len(axes) == 2
    if axes[0] == axes[1]:
        return insert(base, axes[0], 2, 3) is None
    if not may_pass(base, axes[0], 0, *axes):
        return True
    return two_carriers(base, *axes, 3) is None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deletions", nargs=2, type=int, metavar=("FIRST", "LAST"))
    parser.add_argument("--allow-incidental-triple", action="store_true")
    args = parser.parse_args()
    if args.deletions and not 1 <= args.deletions[0] <= args.deletions[1] <= 18102:
        parser.error("deletion interval outside the catalogue")
    counts, tested = Counter(), Counter()
    unresolved = set()
    for index, dead in enumerate(deletions(), 1):
        if args.deletions and not args.deletions[0] <= index <= args.deletions[1]:
            continue
        for family, origin, hard, full, _, options, external, good in deletion_cases(dead):
            for used in good:
                counts[family, origin, population(hard), full, used] += 1
            old = tuple(p for i, p in enumerate(OLD) if i not in dead)
            for support in support_vectors(options, external, hard, origin, good):
                ray, = (LINES[i] for i, r in support if r == 3)
                tested[family, origin, "support vectors"] += 1
                for fixed, moving in geometries(support, origin, args.allow_incidental_triple):
                    tested[family, "geometric layouts", len(moving)] += 1
                    if not first_old_lines(dead, fixed, len(moving)):
                        continue
                    tested[family, "old determinant survivors", len(moving)] += 1
                    if not excludes(old, fixed, moving, ray, args.allow_incidental_triple):
                        if not unresolved:
                            print("first open layout", dead, support, fixed, moving, flush=True)
                        unresolved.add((dead, support, fixed, moving))
        if index % 500 == 0:
            print(index, "counts", len(counts), "unresolved", len(unresolved), flush=True)
    print("one-triple incidence profiles", sorted(counts.items()))
    print("tested", sorted(tested.items(), key=str))
    print("unresolved", len(unresolved))
    for record in sorted(unresolved)[:20]:
        print(record)
    assert not unresolved


if __name__ == "__main__":
    main()
