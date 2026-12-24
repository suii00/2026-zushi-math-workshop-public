"""A selected four-addition exterior line with one original point in the six-plus-three case."""
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import combinations, product
from operator import or_

from audit_low_usefulness import LINES, OLD, OLD_SET, ON, RICH, bits, meet, population, side
from collinear_insert15 import insert
from fifteen_general15 import deletions, retained_rows, roles
from fifteen_seven_collinear15 import HardPivots, background
from fifteen_six_collinear_exteriors15 import sparse_possible
from mixed_axis_sweep15 import may_pass
from seven_general15 import samples_on_line
from shared_four_placements15 import DeletionScreen, rank, sign_row
from sixteen_disjoint_short_four15 import DATA, EQUATIONS
from sixteen_five_four_sparse15 import fixed_lines_pass
from sixteen_five_old_axis15 import incident
from sixteen_five_three_axes15 import affine_order
from sixteen_five_triangle15 import at
from sixteen_general_bound15 import ORIGIN


def no_exterior_hub(counts):
    for dead in deletions():
        hard, rows, _ = retained_rows(dead)
        if population(hard) != 9:
            continue
        options = {i: {(m, int(n > 0)) for r, m, n in choices if r == 2 and m}
                   for i, choices in roles(rows, hard)}
        for arms in combinations([i for i, row in options.items() if row], 3):
            for assignment in product(*(options[i] for i in arms)):
                fresh = sum(v for _, v in assignment)
                if fresh == 0:
                    continue
                remaining = hard & ~reduce(or_, (m for m, _ in assignment), 0)
                if population(remaining) > 3+int(fresh >= 2):
                    continue
                allow_old = (-1,) + tuple(q for q in range(21) if fresh >= 2 and remaining & (1 << q)
                                          and all(side(LINES[i], OLD[q]) for i in arms))
                for q in allow_old:
                    need = remaining if q < 0 else remaining & ~(1 << q)
                    for l in incident(need):
                        if l in arms or (q >= 0 and not side(LINES[l], OLD[q])):
                            continue
                        counts['no hub, tentative old axis'] += 1
                        hits = {at(l, i) for i in arms}
                        assert None in hits or any(sum(not side(LINES[i], p) for p in hits) != 1 for i in arms)


def carrier_groups():
    for m in range(len(LINES), len(EQUATIONS)):
        line = EQUATIONS[m]
        q, = DATA[m][0]
        hubs = (*DATA[m][1], *((ORIGIN,) if DATA[m][2] else ()))
        groups = defaultdict(set)
        for i in RICH:
            p = meet(line, LINES[i])
            if p:
                groups[p].add(i)
        for hub in hubs:
            for k in (1, 2, 3):
                for rest in combinations(groups.keys()-{hub}, k-1):
                    outside = tuple(sorted((hub, *rest)))
                    rich = sorted(set.union(*(groups[p] for p in outside)))
                    for n in range(3, len(rich)+1):
                        for arms in combinations(rich, n):
                            if all(groups[p].intersection(arms) for p in rest):
                                yield m, q, arms, outside


@lru_cache(maxsize=32768)
def axial_layout(m, l, exterior, arms):
    if l in arms or any(not side(LINES[l], p) for p in exterior):
        return None
    x = meet(LINES[l], EQUATIONS[m])
    axial = {at(l, i) for i in arms}
    if x is None or x in axial or None in axial or x in exterior or axial & set(exterior):
        return None
    axial.add(x)
    fixed = exterior+tuple(sorted(axial))
    if any(sum(not side(LINES[i], p) for p in fixed) != 2 for i in arms):
        return None
    return fixed, 6-len(axial), 3-len(exterior), x


def possible_old(dead, i, r, fixed):
    _, hard, scores = background(dead)
    ranks = tuple(sorted(rank(i, p) for p in fixed if not sign_row(p)[i]))
    on = r-len(ranks)
    off = 9-len(fixed)-on
    if min(on, off) < 0:
        return 0
    floor = DeletionScreen.floor(scores[i]+sum(sign_row(p)[i] for p in fixed), off)
    order = [q for q in ON[i] if q not in dead]
    return bits(q for j, q in enumerate(order) if hard & (1 << q) and
                abs(len(order)-1-2*j+len(ranks)-2*sum(t <= ON[i].index(q) for t in ranks))+on > floor)


def original_axes(dead, gap, m, q, arms, exterior, counts):
    old, hard, _ = background(dead)
    center = affine_order(OLD[q])
    ext = tuple(map(affine_order, exterior))
    if hard & (1 << q) and min(ext) < center < max(ext):
        return
    for l in incident(gap):
        if not side(LINES[l], OLD[q]):
            continue
        layout = axial_layout(m, l, exterior, arms)
        if layout is None:
            continue
        fixed, n, nf, x = layout
        counts['original-axis layouts', n, nf] += 1
        axial_and_ext = (*ext, affine_order(x))
        if hard & (1 << q) and min(axial_and_ext) < center < max(axial_and_ext):
            continue
        remaining = hard & ~(1 << q)
        for i in arms:
            mask = possible_old(dead, i, 2, fixed)
            if not mask:
                break
            remaining &= ~mask
        else:
            if remaining & ~possible_old(dead, l, 6, fixed):
                continue
            counts['original-axis hard covers', n, nf] += 1
            base = old+fixed
            if not fixed_lines_pass(base, 3-n-nf):
                continue
            if n and nf:
                assert not may_pass(base, LINES[l], n, EQUATIONS[m], EQUATIONS[m] if nf == 2 else None)
            elif n or nf:
                assert insert(base, LINES[l] if n else EQUATIONS[m], n+nf, 3) is None
            else:
                raise AssertionError((dead, l, m, fixed))


def exterior_line_roles(dead, m, q, exterior):
    old, hard, _ = background(dead)
    floor = DeletionScreen.floor(sum(side(EQUATIONS[m], p) for p in old), 5)
    entries = sorted([(affine_order(OLD[q]), q)] + [(affine_order(p), 21+j) for j, p in enumerate(exterior)])
    fixed = [j for _, j in entries]
    out = set()
    for k in range(5):
        order = fixed[:k]+[24]+fixed[k:]
        good = [x for j, x in enumerate(order) if abs(2*j-4) > floor]
        if good and (not hard & (1 << q) or q in good):
            out.add((hard & bits(i for i in good if i < 21),
                     bits(i-21 for i in good if 21 <= i < 24), good.count(24)))
    return out


@lru_cache(maxsize=1024)
def samples(m, exterior):
    if len(exterior) == 3:
        return (exterior,)
    assert len(exterior) == 2
    return tuple(exterior+(p,) for p in samples_on_line(EQUATIONS[m], OLD+exterior)
                 if p not in OLD_SET and p not in exterior)


def main():
    pivots, counts = HardPivots(), Counter()
    no_exterior_hub(counts)
    retained = [sum(1 << ix for ix, dead in enumerate(pivots.deletions) if q not in dead) for q in range(21)]

    @lru_cache(maxsize=15000)
    def coarse(arms, q):
        return pivots.outside_axis(tuple((i, 2) for i in arms), (), retained[q], exempt=q)[0]

    for m, q, arms, outside in carrier_groups():
        start = coarse(arms, q)
        if not start:
            continue
        eligible, uncovered = pivots.outside_axis(tuple((i, 2) for i in arms), outside, start, exempt=q)
        while eligible:
            bit = eligible & -eligible
            eligible -= bit
            dead = pivots.deletions[bit.bit_length()-1]
            gap = bits(j for j, mask in enumerate(uncovered) if mask & bit)
            original_axes(dead, gap, m, q, arms, outside, counts)
            if population(gap) > 1:
                continue
            counts['sparse layouts', len(outside)] += 1
            for exterior in samples(m, outside):
                counts['sparse cells', len(outside)] += 1
                choices = exterior_line_roles(dead, m, q, exterior)
                if choices and sparse_possible(dead, None, 0, arms, exterior, (choices,)):
                    assert population(gap) == 1
                    z = OLD[gap.bit_length()-1]
                    conflict = sum(not side(LINES[i], z) for i in arms)
                    counts['forced intersection is old', len(outside), conflict] += 1
                    assert conflict
    print(sorted(counts.items(), key=str))


if __name__ == '__main__':
    main()
