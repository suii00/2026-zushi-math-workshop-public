"""Nine additions with several selected triple supports and no longer support."""

import argparse
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations, combinations_with_replacement

from audit_low_usefulness import LINES, OLD, bits, population, side
from fifteen_general15 import crossing, deletions, first_old_lines, retained_rows
from fifteen_one_triple15 import (
    THIN, accounts, exact_triple, excludes, origin_hard, original_rows,
    rich_options, support_vectors, thin_hub, thin_options,
)
from fifteen_thin_incidence15 import (
    THIN_AXES, compatible_axis_masks, compatible_sparse_axis_masks, rich_mask_at,
)
from sixteen_disjoint_short_four15 import pair_positions
from sixteen_general_bound15 import CENTRAL, ORIGIN, before_origin


THIN_INDEX = {line: i for i, line in enumerate(THIN_AXES)}
RICH_CAP = (18, 16, 14, 12, 11, 10, 9)


@lru_cache(maxsize=32768)
def thin_intersections(rays):
    joint = {}
    for i, j in combinations(rays, 2):
        p = crossing(i, j)
        if p is not None:
            joint.setdefault(p, set()).update((i, j))
    for i in rays:
        p = thin_hub(i)
        if p is not None:
            joint.setdefault(p, set()).add(i)
    return tuple(sorted((p, len(axes)) for p, axes in joint.items()))


@cache
def incidence_data(rays):
    bonus = 0
    required = 0
    for point, count in thin_intersections(rays):
        through = rich_mask_at(point)
        gain = count+through.bit_count()-2
        if gain > 0:
            bonus += gain
            required |= through
    return 18-3*len(rays)+bonus, required


def incidence_cap(rays):
    return incidence_data(rays)[0]


def verify_caps():
    for e in range(1, 4):
        hist = Counter(incidence_cap(rays) for rays in combinations(sorted(THIN), e))
        assert max(hist) == RICH_CAP[e]
        print("thin axes and rich cap", e, sorted(hist.items()))


def joined(roles):
    combined = {0: 0}
    for opts in roles:
        best = {}
        for mask, fresh in combined.items():
            for more, new in opts:
                target = mask | more
                best[target] = max(best.get(target,-1), fresh+new)
        combined = best
    return tuple(combined.items())


def arithmetic(dead, e, total):
    old_hard, _, full = retained_rows(dead)
    rows = original_rows(dead)
    t = total-e
    for origin in (False, True):
        hard = origin_hard(rows, dead) if origin else old_hard
        cap = RICH_CAP[e]+origin
        if population(hard)+9-origin > cap+2*full+t+2*e:
            continue
        if origin and not t:
            continue
        anchors = tuple(i for i in CENTRAL if len(rows[i][0]) == 2 and
                        len({before_origin(p) for p in rows[i][0]}) == 1) if origin else (None,)
        if not anchors:
            continue
        thin = tuple(thin_options(rows, hard)) if e else ()
        if len(thin) < e:
            continue
        loose_roles = {role for _, opts in thin for role in opts}
        external = ((None, joined((loose_roles,)*e)),) if e else ()
        for anchor in anchors:
            rich = tuple(rich_options(rows, hard, origin, bool(t), require_origin_on=anchor))
            if any(not opts for _, opts in rich):
                continue
            allowed = accounts(rich, external, hard, origin, cap=cap, count_triple=t)
            if allowed:
                yield origin, hard, full, rich, thin, allowed


def thin_groups(thin, count, minimum):
    indexed = (count == 4 and minimum >= 2) or (count == 5 and minimum >= 3)
    sparse = count == 5 and minimum in (1,2)
    if not indexed and not sparse:
        yield from combinations(thin, count)
        return
    choices = {THIN_INDEX[line]: (line, roles) for line, roles in thin}
    available = bits(choices)
    axis_masks = compatible_axis_masks if indexed else compatible_sparse_axis_masks
    for mask in axis_masks(count, minimum, available):
        selected = []
        while mask:
            bit = mask & -mask
            selected.append(choices[bit.bit_length()-1])
            mask ^= bit
        yield tuple(selected)


def supports(rich, thin, hard, origin, allowed, e, total):
    if not e:
        yield from support_vectors(rich, (), hard, origin, allowed, need_triples=total)
        return
    groups = {}
    tight = {}
    required_bonus = allowed[0]-(18-3*e+origin)
    for axes in thin_groups(thin, e, required_bonus):
        indices, roles = zip(*axes)
        rays = tuple(sorted(indices))
        cap, required = incidence_data(rays)
        cap += origin
        if cap >= allowed[0]:
            groups.setdefault(cap, []).append((indices, joined(roles)))
            if cap in allowed:
                tight[indices] = required
    for cap, external in groups.items():
        viable = tuple(i for i in allowed if i <= cap)
        # Attaining the cap requires every positive incidence bonus. Each
        # original-rich line through such a point must itself be selected.
        def accepts(indices, used, mask):
            return used < cap or not tight[indices] & ~mask

        yield from support_vectors(rich, external, hard, origin, viable, need_triples=total-e,
                                   accept_external=accepts)


@lru_cache(maxsize=8192)
def placements(support, origin):
    triple = tuple(i for i, r in support if r == 3)
    thin = tuple(i for i in triple if i in THIN)
    initial = (ORIGIN,) if origin else ()
    lines = tuple(i for i, _ in support)
    holes = tuple(r-int(origin and not side(LINES[i], ORIGIN)) for i,r in support)
    exceptional = []
    for p, _ in thin_intersections(thin):
        on = tuple(j for j,i in enumerate(lines) if not side(LINES[i], p))
        if len(on) != 2:
            exceptional.append((p,on))
    # A two-incidence point is already represented by its pair of lines.
    special = tuple(p for p, _ in exceptional)
    incidences = tuple(on for _, on in exceptional)
    blocked = frozenset(special)
    bonus = [0]*(len(special)+1)
    for j in reversed(range(len(special))):
        bonus[j] = bonus[j+1]+max(0,len(incidences[j])-2)

    def anchored(j, fixed, residual, deficit):
        if len(fixed)>9 or deficit>bonus[j]:
            return
        if j == len(special):
            yield fixed, residual, -deficit
            return
        yield from anchored(j+1,fixed,residual,deficit)
        on = incidences[j]
        if all(residual[k] for k in on):
            lower = tuple(r-(k in on) for k,r in enumerate(residual))
            yield from anchored(j+1,(*fixed,special[j]),lower,deficit+2-len(on))

    result = set()
    for fixed, residual, free in anchored(0,initial,holes,sum(holes)-2*(9-len(initial))):
        axes = tuple(i for i,r in zip(lines,residual) if r)
        for moving in combinations_with_replacement(axes, free):
            paired = [(i, r-moving.count(i)) for i,r in zip(lines,residual)]
            if any(r < 0 for _,r in paired):
                continue
            demand = tuple((i,r) for i,r in paired if r)
            for pair in pair_positions(demand, blocked, crossing):
                fresh = (*fixed, *pair)
                assert len(fresh)+free == 9
                if all(exact_triple(fresh, LINES[i], incidental=True) for i in triple):
                    result.add((tuple(sorted(fresh)), moving))
    return tuple(sorted(result))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--thin", required=True, type=int, choices=range(7))
    parser.add_argument("--total", type=int, default=3, choices=range(3,10))
    parser.add_argument("--deletions", nargs=2, type=int, default=(1,18102), metavar=("FIRST", "LAST"))
    parser.add_argument("--census", action="store_true")
    parser.add_argument("--verify-caps", action="store_true")
    args = parser.parse_args()
    if args.thin > args.total:
        parser.error("the number of thin supports exceeds the total number of triples")
    if not 1 <= args.deletions[0] <= args.deletions[1] <= 18102:
        parser.error("deletion interval outside the catalogue")
    if args.verify_caps:
        verify_caps()
    incidence, tests = Counter(), Counter()
    unresolved = set()
    for index, dead in enumerate(deletions(), 1):
        if not args.deletions[0] <= index <= args.deletions[1]:
            continue
        for origin, hard, full, rich, thin, allowed in arithmetic(dead, args.thin, args.total):
            for used in allowed:
                incidence[origin, population(hard), full, used] += 1
            if args.census:
                continue
            old = tuple(p for i, p in enumerate(OLD) if i not in dead)
            for support in supports(rich, thin, hard, origin, allowed, args.thin, args.total):
                tests["supports", origin] += 1
                ray = next(LINES[i] for i, r in support if r == 3)
                for fixed, moving in placements(support, origin):
                    free = len(moving)
                    tests["layouts", origin, free] += 1
                    if not first_old_lines(dead, fixed, free):
                        continue
                    tests["old determinant survivors", origin, free] += 1
                    if free <= 2 and excludes(old, fixed, moving, ray, incidental=True):
                        continue
                    if not unresolved:
                        print("first open layout", dead, support, fixed, moving, flush=True)
                    unresolved.add((dead, support, fixed, moving))
        if index % 1000 == 0:
            print(index, "profiles", len(incidence), "unresolved", len(unresolved), flush=True)
    print("three-triple incidence profiles", sorted(incidence.items()))
    print("tested", sorted(tests.items(), key=str))
    print("unresolved", len(unresolved))
    for record in sorted(unresolved)[:20]:
        print(record)
    assert not unresolved


if __name__ == "__main__":
    main()
