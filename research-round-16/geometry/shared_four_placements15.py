"""Slot assignments and deletion masks for fixed and pencil shared-four configurations."""
from collections import Counter, defaultdict
from functools import cache, lru_cache, reduce
from itertools import product
from operator import or_

from audit_low_usefulness import LINES, OLD, OLD_SET, ON, RICH, min_balance, population, side
from seven_general15 import samples_on_line
from sixteen_five_four_sparse15 import pencil_lines
from sixteen_five_outer15 import deletion_orbits
from sixteen_five_three_axes15 import affine_order
from sixteen_five_triangle15 import at, rich_on
from sixteen_general_bound15 import deletion_rows
from sixteen_shared_four_arms15 import hit
from sixteen_shared_four_three15 import old_profile


@cache
def slots(arms, rays, extra=None):
    result = set()
    for labels in product(range(3), repeat=len(arms)):
        parts, forced = [], []
        for j in range(3):
            carriers = [i for i, label in zip(arms, labels) if label == j]
            if j < 2:
                carriers.append(rays[j])
            elif extra is not None:
                carriers.append(extra)
            if len(carriers) >= 2:
                p = at(carriers[0], carriers[1])
                if p is None or any(side(LINES[i], p) for i in carriers):
                    break
                parts.append(('point', p))
                forced.append(p)
            elif carriers:
                parts.append(('line', carriers[0]))
            else:
                parts.append(('free', None))
        if len(parts) == 3 and len(set(forced)) == len(forced):
            result.add(tuple(parts))
    return result


def located(axis, positions):
    fixed, free = [], 0
    for kind, value in positions:
        if kind == 'point':
            if side(axis, value):
                return (), 0
            fixed.append(value)
        elif kind == 'line':
            p = hit(axis, value)
            if p is None:
                return (), 0
            fixed.append(p)
        else:
            free += 1
    return (tuple(fixed), free) if len(set(fixed)) == len(fixed) else ((), 0)


@lru_cache(maxsize=65536)
def sign_row(p):
    x, y, z = p
    return tuple((v > 0)-(v < 0) for a, b, c in LINES for v in (a*x+b*y+c*z,))


@lru_cache(maxsize=32768)
def rank(i, p):
    return sum(affine_order(OLD[j]) < affine_order(p) for j in ON[i])


class DeletionScreen:
    def __init__(self):
        self.deletions = list(deletion_orbits())
        self.full = (1 << len(self.deletions))-1
        self.stats = Counter()
        self.hard = [defaultdict(int) for _ in LINES]
        self.original = [defaultdict(int) for _ in LINES]
        self.rank_scores = [[defaultdict(int) for _ in range(len(pts)+1)] for pts in ON]
        for j, dead in enumerate(self.deletions):
            hard, rows = deletion_rows(dead)
            bit = 1 << j
            for i, (order, score) in rows.items():
                n = len(order)
                self.original[i][n, score] |= bit
                for r in range(len(ON[i])+1):
                    ray = n-2*sum(q in order for q in ON[i][:r])
                    self.rank_scores[i][r][ray, score] |= bit
                if i in RICH:
                    for k, p in enumerate(order):
                        if hard & (1 << p):
                            self.hard[i][ON[i].index(p), n-2*k-1, score] |= bit
        self.allowed, self.priority = {}, {}
        for k in (0, 1, 2):
            allowed = []
            for groups in self.original:
                values = defaultdict(int)
                for (_, score), mask in groups.items():
                    values[score] |= mask
                allowed.append([self.full ^ reduce(or_, (values[v] for v in range(-s-2+k, -s+3-k)), 0)
                                for s in range(-8, 9)])
            self.allowed[k] = allowed
            self.priority[k] = sorted(range(len(LINES)), key=lambda i: sum(population(allowed[i][x]) for x in range(3, 14)))

    @staticmethod
    @cache
    def floor(score, free):
        return min((abs(score+2*j-free) for j in range(free+1) if abs(score+2*j-free) >= 3), default=100)

    @lru_cache(maxsize=100000)
    def hard_options(self, i, free, shift, orders):
        valid = 0
        for (j, old_ray, score), mask in self.hard[i].items():
            ray = old_ray+2-2*sum(q <= j for q in orders)
            if abs(ray) > self.floor(score+shift, free):
                valid |= mask
        return valid

    @cache
    def triple_options(self, i, free, shift, at_rank, new_ray):
        source = self.original[i] if at_rank < 0 else self.rank_scores[i][at_rank]
        valid = 0
        for (n, score), mask in source.items():
            cap = n+2 if at_rank < 0 else abs(n+new_ray)
            if cap > self.floor(score+shift, free):
                valid |= mask
        return valid

    def possible(self, rays, arms, fresh, free):
        p = at(*rays)
        mask, outside_options = self.full, 0
        signs = [sign_row(q) for q in fresh]
        for i in arms:
            on = tuple(j for j, row in enumerate(signs) if row[i] == 0)
            if len(on) != 2:
                return 0
            orders = tuple(sorted(rank(i, fresh[j]) for j in on))
            mask &= self.hard_options(i, free, sum(row[i] for row in signs), orders)
            if not mask:
                return 0
        exterior_forced = not (rich_on(p) - set(rays))
        for i in rays:
            shift = sum(row[i] for row in signs)
            mask &= self.triple_options(i, free, shift, -1, 0)
            if not mask:
                return 0
            if exterior_forced:
                point = affine_order(p)
                new_ray = sum((v > point)-(v < point) for v in
                              (affine_order(fresh[j]) for j, row in enumerate(signs) if not row[i]))
                outside_options |= self.triple_options(i, free, shift, rank(i, p), new_ray)
        if exterior_forced:
            mask &= outside_options
        for i in self.priority[free]:
            mask &= self.allowed[free][i][8+sum(row[i] for row in signs)]
            if not mask:
                break
        return mask

    def check(self, rays, arms, fresh, moving, phase, moving_pencil=False):
        free = len(moving)
        mask = self.possible(rays, arms, fresh, free)
        self.stats['surviving original lines', phase, free] += population(mask)
        while mask:
            bit = mask & -mask
            mask -= bit
            dead = self.deletions[bit.bit_length()-1]
            old, table = old_profile(dead)
            base = old+fresh
            if min_balance(base)+free <= 2:
                continue
            assert free == 1, (rays, arms, fresh, dead)
            if moving_pencil:
                # These cuts on the fixed carrier are independent of pencil angle.
                assert not any(all(abs(score+sum(side(l, p) for p in fresh)+side(l, q)) >= 3 for l, score in table)
                               for q in samples_on_line(moving[0], OLD)), (rays, arms, dead)
            else:
                assert not any(min_balance(base+(q,)) >= 3 for q in samples_on_line(moving[0], OLD+fresh)
                               if q not in OLD_SET and q not in fresh), (rays, arms, dead)


def sweep_pencil(screen, rays, arms, axis, slots_on_pencil, fixed_on_axis, free_on_axis):
    from audit_low_usefulness import meet
    p = at(*rays)
    anchors = [q for kind, q in slots_on_pencil if kind == 'point']
    assert len(anchors) == 1 and all(kind != 'free' for kind, _ in slots_on_pencil)
    q = anchors[0]
    carriers = tuple(LINES[i] for kind, i in slots_on_pencil if kind == 'line') + (axis,)
    if any(not side(line, q) for line in carriers):
        return
    fixed = fixed_on_axis + (q, p)
    for v in pencil_lines(carriers, OLD+fixed, q):
        if not side(v, p):
            continue
        moving = tuple(meet(v, line) for line in carriers)
        if None in moving or len(set(fixed) | set(moving)) != len(fixed)+len(moving):
            continue
        screen.stats['pencil samples', free_on_axis] += 1
        screen.check(rays, arms, fixed+moving, (axis,) if free_on_axis else (), 'pencil', bool(free_on_axis))
