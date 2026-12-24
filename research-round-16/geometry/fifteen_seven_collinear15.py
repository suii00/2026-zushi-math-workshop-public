"""Seven additions on an arbitrary real line after retaining fifteen original points."""
from collections import Counter, defaultdict
from functools import cache, lru_cache, reduce
from itertools import combinations
from operator import or_

from audit_low_usefulness import BASE, LINES, OLD, OLD_SIGNS, ON, RICH, bits, cross, population, side
from collinear_insert15 import insert
from fifteen_general15 import deletions, retained_rows
from seven_general15 import possible_pivots
from shared_four_placements15 import DeletionScreen, rank, sign_row
from sixteen_five_old_axis15 import incident
from sixteen_five_three_axes15 import affine_order
from sixteen_five_triangle15 import at, rich_on
from sixteen_general_bound15 import ORIGIN


def exterior(carriers):
    if len(carriers) == 1:
        return 'line', carriers[0]
    q = at(carriers[0], carriers[1])
    if q and all(not side(LINES[i], q) for i in carriers[2:]):
        return 'point', q


def geometry():
    groups = defaultdict(set)

    def save(join, r, first, second):
        extra = () if join is None else (join,)
        b, c = exterior((*first, *extra)), exterior((*second, *extra))
        if not b or not c or b == c:
            return
        for hub, opposite in ((b, second), (c, first)):
            if hub[0] == 'point' and any(not side(LINES[i], hub[1]) for i in opposite):
                return
        if r == 2 and ('point', ORIGIN) in (b, c):
            return
        groups[tuple(sorted((*first, *second))), join, r].add(tuple(sorted((b, c))))

    for join in (None, *range(len(LINES))):
        loads = (0,) if join is None else ((2, 3) if join in RICH else (3,))
        for r in loads:
            for n in ((3, 4) if join is None else (2, 3)):
                for arms in combinations([i for i in RICH if i != join], n):
                    for first in combinations(arms, 2 if n >= 3 else 1):
                        save(join, r, first, tuple(i for i in arms if i not in first))
                    if join is not None and n == 2:
                        save(join, r, arms, ())
    return groups


class HardPivots:
    def __init__(self):
        self.deletions = list(deletions())
        self.full = (1 << len(self.deletions))-1
        self.hard = [0]*21
        self.groups = [defaultdict(int) for _ in LINES]
        for ix, dead in enumerate(self.deletions):
            mask, _, _ = retained_rows(dead)
            bit = 1 << ix
            for q in range(21):
                if mask & (1 << q):
                    self.hard[q] |= bit
            for i, row in enumerate(ON):
                order = [q for q in row if q not in dead]
                if len(order) < 2:
                    continue
                score = BASE[i]-sum(OLD_SIGNS[j][i] for j in dead)
                for j, q in enumerate(order):
                    if mask & (1 << q):
                        self.groups[i][row.index(q), len(order)-1-2*j, score] |= bit

    @lru_cache(maxsize=65536)
    def line_options(self, i, ranks, shift, on, off):
        masks = defaultdict(int)
        for (j, old_ray, score), mask in self.groups[i].items():
            ray = old_ray+len(ranks)-2*sum(q <= j for q in ranks)
            if abs(ray)+on > DeletionScreen.floor(score+shift, off):
                masks[ON[i][j]] |= mask
        return masks

    def outside_axis(self, supports, fixed, eligible, optional=(), exempt=None):
        covered = defaultdict(int)
        for i, r in supports:
            ranks = tuple(sorted(rank(i, q) for q in fixed if not sign_row(q)[i]))
            on = r-len(ranks)
            off = 9-len(fixed)-on
            if min(on, off) < 0:
                return 0, ()
            options = self.line_options(i, ranks, sum(sign_row(q)[i] for q in fixed), on, off)
            if i not in optional:
                eligible &= reduce(or_, options.values(), 0)
            if not eligible:
                return 0, ()
            for q, mask in options.items():
                covered[q] |= mask
        missing = [0 if q == exempt else mask & eligible & ~covered[q] for q, mask in enumerate(self.hard)]
        counts = [0]*4
        for mask in missing:
            for k in (3, 2, 1):
                counts[k] |= counts[k-1] & mask
            counts[0] |= mask
        return eligible & ~counts[3], missing


@cache
def background(dead):
    hard = retained_rows(dead)[0]
    old = tuple(p for j, p in enumerate(OLD) if j not in dead)
    score = tuple(BASE[i]-sum(OLD_SIGNS[j][i] for j in dead) for i in range(len(LINES)))
    return old, hard, score


def original_axes(dead, gap, arms, join, r, ext, counts):
    old, hard, score = background(dead)
    exterior_fixed = tuple(p for tag, p in ext if tag == 'point')
    outsider = tuple(i for tag, i in ext if tag == 'line')
    other = arms + (() if join is None else (join,))
    attached = arms + ((join,) if r == 3 else ())
    for l in incident(gap):
        if l in other or any(not side(LINES[l], q) for q in exterior_fixed):
            continue
        hits = {at(l, i) for i in attached}
        if None in hits or set(exterior_fixed) & hits:
            continue
        fixed = exterior_fixed + tuple(sorted(hits))
        n = 7-len(hits)
        moving = (l,)*n + outsider
        loads = [(l, 7), *((i, 2) for i in arms)]
        if join is not None:
            loads.append((join, r))
        if any(sum(not side(LINES[i], p) for p in fixed)+moving.count(i) != g for i, g in loads):
            continue
        counts['original-axis layouts', len(outsider)] += 1
        todo = hard
        for i in (*other, l):
            mask = possible_pivots(old, fixed, moving, i, hard & bits(ON[i]), score[i])
            if not mask:
                break
            todo &= ~mask
        else:
            if not todo:
                counts['located hard cover', len(outsider)] += 1
                assert not outsider
                assert insert(old+fixed, LINES[l], n, 3) is None, (dead, l, fixed)


@cache
def exterior_roles(dead, i, points, r, hard, mandatory):
    order = [q for q in ON[i] if q not in dead]
    known = [j for j, p in enumerate(points) if not side(LINES[i], p)]
    n = r-len(known)
    if n < 0:
        return ()
    score = background(dead)[2][i]+sum(side(LINES[i], p) for p in points)
    floor = DeletionScreen.floor(score, 9-len(points)-n)
    entries = sorted([(affine_order(OLD[q]), q) for q in order] +
                     [(affine_order(points[j]), 21+j) for j in known])
    size = len(entries)+n
    result = set()
    for inserted in combinations(range(size), n):
        fixed = iter(q for _, q in entries)
        labels = [23 if j in inserted else next(fixed) for j in range(size)]
        good = [q for j, q in enumerate(labels) if abs(2*j+1-size) > floor]
        mask = hard & bits(q for q in good if q < 21)
        if mandatory:
            assert population(mask) <= 2
        if not mandatory or population(mask) == 2:
            result.add((mask, bits(q-21 for q in good if 21 <= q < 23)))
    return result


def sparse_axis(dead, gap, arms, join, supports, points, counts):
    hard = background(dead)[1]
    assert len(points) == 2 and len(supports) == 4 and population(hard) == 9
    states = {(0, 0)}
    for i, r in supports:
        options = exterior_roles(dead, i, points, r, hard & ~gap, True)
        states = {(a | c, b | d) for a, b in states for c, d in options}
    masks = {b for a, b in states if a == hard & ~gap}
    if not masks:
        return
    counts['saturated sparse hard covers', len(arms)] += 1
    extra = set(rich_on(points[0]) | rich_on(points[1]))
    k = cross(*points)
    possible_join = LINES.index(k) if k in LINES else None
    if possible_join is not None:
        extra.add(possible_join)
    for i in extra - {i for i, _ in supports}:
        loads = (2, 3) if i == possible_join else (1, 2)
        options = {b for r in loads for _, b in exterior_roles(dead, i, points, r, hard, False)}
        masks = {a | b for a in masks for b in (0, *options)}
    assert 3 not in masks, (dead, gap, arms, join, points)


def main():
    groups, pivot, counts = geometry(), HardPivots(), Counter()
    print('hard support groups and exterior layouts', len(groups), sum(map(len, groups.values())))
    for (arms, join, r), layouts in groups.items():
        supports = tuple((i, 2) for i in arms) + (() if join is None else ((join, r),))
        coarse, _ = pivot.outside_axis(supports, (), pivot.full)
        if not coarse:
            continue
        for ext in layouts:
            fixed = tuple(q for tag, q in ext if tag == 'point')
            eligible, missing = pivot.outside_axis(supports, fixed, coarse)
            while eligible:
                bit = eligible & -eligible
                eligible -= bit
                gap = bits(q for q, mask in enumerate(missing) if mask & bit)
                assert gap
                dead = pivot.deletions[bit.bit_length()-1]
                counts['outside constraints', len(arms), r, len(fixed)] += 1
                original_axes(dead, gap, arms, join, r, ext, counts)
                if population(gap) == 1:
                    sparse_axis(dead, gap, arms, join, supports, fixed, counts)
    print(sorted(counts.items(), key=str))


if __name__ == '__main__':
    main()
