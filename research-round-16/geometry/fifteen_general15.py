"""General-position additions with fifteen retained Table 3 points."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement

from audit_low_usefulness import BASE, LINES, OLD, OLD_SET, OLD_SIGNS, ON, RICH, bits, cross, meet, population, side, signs
from collinear_insert15 import insert
from mixed_axis_sweep15 import may_pass
from rotating_extension import rotate
from seven_general15 import samples_on_line
from sixteen_disjoint_short_four15 import pair_positions
from sixteen_five_four_sparse15 import fixed_lines_pass
from sixteen_general_bound15 import ORIGIN
from two_carrier_insert15 import two_carriers


def deletions():
    turn = tuple(OLD.index(rotate(p)) for p in OLD)
    for dead in combinations(range(len(OLD)), 6):
        second = tuple(sorted(turn[p] for p in dead))
        third = tuple(sorted(turn[p] for p in second))
        if dead == min(dead, second, third):
            yield dead


@cache
def smallest_off(score, new):
    outside = 9-new
    return min((abs(score+2*j-outside) for j in range(outside+1)
                if abs(score+2*j-outside) >= 3), default=24)


def retained_rows(dead):
    hard = ((1 << len(OLD))-1) ^ bits(dead)
    rows = []
    full = 0
    for i in RICH:
        old = tuple(p for p in ON[i] if p not in dead)
        if len(old) < 3:
            continue
        full += len(old) == 5
        score = BASE[i]-sum(OLD_SIGNS[j][i] for j in dead)
        for r in (0, 1):
            floor = smallest_off(score, r)
            hard &= ~bits(p for j, p in enumerate(old) if abs(2*j+1-len(old))+r > floor)
        rows.append((i, old, score))
    return hard, tuple(rows), full


@cache
def positions(size, relevant, score, new):
    floor = smallest_off(score, new)
    total = size+new
    eligible = {j for j in range(total) if abs(2*j+1-total) > floor}
    options = set()
    for inserted in combinations(range(total), new):
        held = (j for j in range(total) if j not in inserted)
        mask = bits(i for i, j in enumerate(held) if relevant & (1 << i) and j in eligible)
        options.add((mask, len(eligible.intersection(inserted))))
    return tuple((mask, n) for mask, n in sorted(options)
                 if not any(not mask & ~m and q >= n and (m,q) != (mask,n) for m,q in options))


def roles(rows, hard):
    for i, old, score in rows:
        relevant = bits(j for j, p in enumerate(old) if hard & (1 << p))
        options = [(0, 0, 0)]
        for r in (1, 2):
            for local, fresh in positions(len(old), relevant, score, r):
                if local or fresh:
                    mask = bits(p for j, p in enumerate(old) if local & (1 << j))
                    assert r != 1 or not mask
                    assert population(mask) <= 2
                    options.append((r, mask, fresh))
        yield i, tuple(options)


def allowed_incidence(options, hard):
    unions = [0]*(len(options)+1)
    max_new = [0]*(len(options)+1)
    for j in reversed(range(len(options))):
        m = unions[j+1]
        for _, mask, n in options[j][1]:
            m |= mask
        unions[j] = m
        max_new[j] = max_new[j+1]+max(n for _, _, n in options[j][1])
    if hard & ~unions[0]:
        return ()
    dp = {(0,0):0}
    for j, (_, line) in enumerate(options):
        nxt = {}
        for (used, mask), new in dp.items():
            for r, covered, fresh in line:
                if used+r > 18 or new+fresh+max_new[j+1] < 9:
                    continue
                target = mask | covered
                if hard & ~(target | unions[j+1]):
                    continue
                key = used+r, target
                nxt[key] = max(nxt.get(key,-1), new+fresh)
        dp = nxt
    return tuple(sorted(used for (used, mask), fresh in dp.items() if mask == hard and fresh >= 9))


def support_vectors(options, hard, allowed):
    suffix_mask = [0]*(len(options)+1)
    suffix_new = [0]*(len(options)+1)
    suffix_cost = [0]*(len(options)+1)
    for j in reversed(range(len(options))):
        mask = suffix_mask[j+1]
        for r, m, n in options[j][1]:
            mask |= m
        suffix_mask[j] = mask
        suffix_new[j] = suffix_new[j+1]+max(n for _, _, n in options[j][1])
        suffix_cost[j] = suffix_cost[j+1]+max(r for r, _, _ in options[j][1])
    found = set()

    def visit(j, used, covered, new, vector):
        if hard & ~(covered | suffix_mask[j]) or new+suffix_new[j] < 9:
            return
        if not any(used <= goal <= used+suffix_cost[j] for goal in allowed):
            return
        if j == len(options):
            found.add(vector)
            return
        line, cases = options[j]
        for r, mask, fresh in cases:
            selected = (*vector, (line, r)) if r else vector
            visit(j+1, used+r, covered | mask, new+fresh, selected)

    visit(0, 0, 0, 0, ())
    return found


@cache
def crossing(i, j):
    p = meet(LINES[i], LINES[j])
    return p if p != ORIGIN else None


def general_position(fresh):
    return len(set(fresh)) == len(fresh) and len({cross(p, q) for p, q in combinations(fresh, 2)}) == len(fresh)*(len(fresh)-1)//2


@cache
def geometries(vector, incidental=False):
    n = 18-sum(r for _, r in vector)
    result = set()
    for moving in combinations_with_replacement(tuple(i for i, _ in vector), n):
        demand = [(i, r-moving.count(i)) for i, r in vector]
        if any(r < 0 for _, r in demand):
            continue
        for p in pair_positions(tuple((i, r) for i, r in demand if r), frozenset(), crossing):
            assert len(set(p)) == len(p) == 9-n
            if incidental or general_position(p):
                result.add((tuple(sorted(p)), moving))
    return tuple(sorted(result))


@cache
def old_line_scores(dead):
    active = tuple((i, BASE[i]-sum(OLD_SIGNS[j][i] for j in dead))
                   for i, order in enumerate(ON) if sum(j not in dead for j in order) >= 2)
    return tuple(sorted(active, key=lambda row: abs(row[1])))


def first_old_lines(dead, fresh, n):
    point_signs = tuple(map(signs, fresh))
    for i, score in old_line_scores(dead):
        if abs(score+sum(row[i] for row in point_signs))+n < 3:
            return False
    return True


def excludes(old, fixed, moving, incidental=False):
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
            if (incidental or general_position(fixed+(p,))) and fixed_lines_pass(base+(p,), 3):
                return False
        return True
    if axes[0] == axes[1]:
        return insert(base, axes[0], 2, 3) is None
    if not may_pass(base, axes[0], 0, *axes):
        return True
    return two_carriers(base, *axes, 3) is None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--allow-incidental", action="store_true", help="all selected witnesses still use at most two additions")
    args = parser.parse_args()
    hubs = {p for i, j in combinations(RICH, 2) if (p := meet(LINES[i], LINES[j])) is not None}
    assert Counter(sum(not side(LINES[i], p) for i in RICH) for p in hubs) == {2: 75, 3: 1}
    central = tuple(i for i in RICH if not side(LINES[i], ORIGIN))
    assert len(central) == 3
    for i in central:
        rays = [OLD[p][0:2] < (0,0) for p in ON[i]]
        assert len(rays) == 3 and any(rays) and not all(rays)
    hist, candidates, tested = Counter(), Counter(), Counter()
    unresolved = set()
    for dead in deletions():
        hard, rows, full = retained_rows(dead)
        h = population(hard)
        hist[h, full] += 1
        if h+9 > 18+2*full:
            continue
        options = tuple(roles(rows, hard))
        accounts = allowed_incidence(options, hard)
        for i in accounts:
            candidates[h, full, i] += 1
        if not accounts:
            continue
        old = tuple(p for i, p in enumerate(OLD) if i not in dead)
        for support in support_vectors(options, hard, accounts):
            total = sum(r for _, r in support)
            tested["support vectors", total] += 1
            for fixed, moving in geometries(support, args.allow_incidental):
                tested["geometric layouts", len(moving)] += 1
                if not first_old_lines(dead, fixed, len(moving)):
                    continue
                tested["old determinant survivors", len(moving)] += 1
                if not excludes(old, fixed, moving, args.allow_incidental):
                    unresolved.add((dead, support, fixed, moving))
    assert sum(hist.values()) == 18102
    print("deletion classes by hard old pivots and fully retained five-old lines", sorted(hist.items()))
    print("admissible incidence counts", sorted(candidates.items()))
    print("tested", sorted(tested.items()))
    print("unresolved", len(unresolved))
    for record in sorted(unresolved)[:20]:
        print(record)
    assert not unresolved


if __name__ == "__main__":
    main()
