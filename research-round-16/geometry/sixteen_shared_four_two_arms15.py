"""Two ordinary hard pair lines for one original and one sparse shared four-new axis."""
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import combinations
from operator import or_

from audit_low_usefulness import LINES, OLD, ON, RICH, cross, meet, population, side
from shared_four_placements15 import DeletionScreen, located, rank, sign_row, slots
from sixteen_five_four_sparse15 import base_line_scores, base_lines_pass, pencil_lines
from sixteen_five_outer15 import deletion_orbits
from sixteen_five_triangle15 import at
from sixteen_general_bound15 import deletion_rows
from sixteen_shared_four_arms15 import ORIGINAL, hit, ray_pairs
from sixteen_shared_four_three15 import axis, old_profile


def fixed_carrier_groups():
    for vi, v in enumerate(LINES):
        for arms in combinations([i for i in RICH if i != vi], 2):
            hits = {at(vi, i) for i in arms}
            if None in hits:
                continue
            if len(hits) == 1:
                usable = [i for i in range(len(LINES)) if i not in arms and hit(v, i)]
                candidates = ((i, j) for i, j in combinations(usable, 2)
                              if at(i, j) and hit(v, i) != hit(v, j))
            else:
                candidates = ray_pairs(v, hits, arms)
            for rays in candidates:
                p = at(*rays)
                if not side(v, p) or any(not side(LINES[i], p) for i in arms):
                    continue
                points = hits | {at(vi, i) for i in rays}
                if len(points) <= 3:
                    yield vi, arms, rays, tuple(sorted(points))


def sparse_carrier_states(vi, arms, rays, fixed):
    states = set()
    v, p = LINES[vi], at(*rays)
    for assignment in slots(arms, rays):
        anchors = tuple(q for kind, q in assignment if kind == 'point')
        u = axis(anchors)
        if u == ():
            continue
        if u is None:
            assert len(anchors) == 1
            if anchors[0] != p and side(v, anchors[0]):
                states.add(('pencil', assignment))
            continue
        if u in ORIGINAL or not side(u, p):
            continue
        x = meet(v, u)
        fresh, free = located(u, assignment)
        if x and fresh and not set(fixed) & set(fresh) and x not in (*fixed, *fresh):
            states.add(('fixed', u, tuple(sorted(fresh)), free))
    return states


class HardCoverage:
    def __init__(self):
        self.deletions = list(deletion_orbits())
        self.full = (1 << len(self.deletions))-1
        self.hard = [0]*21
        self.groups = [defaultdict(int) for _ in LINES]
        self.present = [0]*len(LINES)
        for j, dead in enumerate(self.deletions):
            hard, rows = deletion_rows(dead)
            bit = 1 << j
            for q in range(21):
                if hard & (1 << q):
                    self.hard[q] |= bit
            for i, (order, score) in rows.items():
                self.present[i] |= bit
                for k, q in enumerate(order):
                    if hard & (1 << q):
                        self.groups[i][ON[i].index(q), len(order)-1-2*k, score] |= bit

    @lru_cache(maxsize=200000)
    def line_options(self, i, r, ranks, off_count, shift):
        on_count = r-len(ranks)
        if min(on_count, off_count) < 0:
            return {}
        available = defaultdict(int)
        for (j, old_ray, score), mask in self.groups[i].items():
            ray = old_ray+len(ranks)-2*sum(q <= j for q in ranks)
            if abs(ray)+on_count > DeletionScreen.floor(score+shift, off_count):
                available[ON[i][j]] |= mask
        return available

    def cover(self, lines, fresh, eligible):
        rows = [sign_row(q) for q in fresh]
        available = defaultdict(int)
        for i, r in zip(lines, (4, 2, 2, 3, 3)):
            on = [j for j, row in enumerate(rows) if not row[i]]
            ranks = tuple(sorted(rank(i, fresh[j]) for j in on))
            options = self.line_options(i, r, ranks, 8-len(fresh)-(r-len(on)), sum(row[i] for row in rows))
            eligible &= self.present[i]
            if r == 2:
                eligible &= reduce(or_, options.values(), 0)
            if not eligible:
                return 0, ()
            for q, mask in options.items():
                available[q] |= mask
        missing = [eligible & self.hard[q] & ~available[q] for q in range(21)]
        once = twice = 0
        for mask in missing:
            twice |= once & mask
            once |= mask
        return eligible & ~once, tuple(mask & ~twice for mask in missing)


def indices(mask):
    while mask:
        bit = mask & -mask
        mask -= bit
        yield bit.bit_length()-1


def check_geometry(census, vi, p, fixed, assignment, zero, one, counts):
    v = LINES[vi]
    q, = (value for kind, value in assignment if kind == 'point')
    assert len(fixed) == 3 and all(kind != 'free' for kind, _ in assignment)
    carriers = tuple(LINES[i] for kind, i in assignment if kind == 'line') + (v,)
    if any(not side(line, q) for line in carriers):
        return
    constant = (q, p, *fixed)
    for j, mask in [(-1, zero), *enumerate(one)]:
        if not mask:
            continue
        if j < 0:
            candidates = pencil_lines(carriers, OLD+constant, q)
        else:
            candidates = (cross(OLD[j], q),)
        for u in candidates:
            if u in ORIGINAL or not side(u, p):
                continue
            moving = tuple(meet(u, line) for line in carriers)
            if None in moving or len(set(constant)|set(moving)) != 8:
                continue
            for d in indices(mask):
                old, _ = old_profile(census.deletions[d])
                counts['tested directions', j < 0] += 1
                assert not base_lines_pass(base_line_scores(old+constant), moving, 3), (d, vi, u)


def main():
    census, counts = HardCoverage(), Counter()
    for vi, arms, rays, vf in fixed_carrier_groups():
        states = sparse_carrier_states(vi, arms, rays, vf)
        if not states:
            continue
        counts['initial groups'] += 1
        p = at(*rays)
        lines, fresh = (vi, *arms, *rays), (p, *vf)
        zero, one = census.cover(lines, fresh, census.full)
        allowed = zero | reduce(or_, one, 0)
        if not allowed:
            continue
        counts['groups after first hard test'] += 1
        for state in states:
            if state[0] == 'fixed':
                extra = tuple(set(state[2]) | {meet(LINES[vi], state[1])})
            else:
                extra = tuple(q for kind, q in state[1] if kind == 'point')
            if len(set(extra) | set(fresh)) != len(extra)+len(fresh):
                continue
            zero, one = census.cover(lines, fresh+extra, allowed)
            if state[0] == 'fixed':
                one = tuple(mask if not side(state[1], OLD[q]) else 0 for q, mask in enumerate(one))
            if not (zero or any(one)):
                continue
            counts['surviving sparse states'] += 1
            counts['no missing old targets'] += population(zero)
            counts['one missing old target'] += sum(population(mask) for mask in one)
            assert state[0] == 'pencil'
            check_geometry(census, vi, p, vf, state[1], zero, one, counts)
    print(sorted(counts.items(), key=str))


if __name__ == '__main__':
    main()
