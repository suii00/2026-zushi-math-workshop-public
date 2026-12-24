"""Two sparse four-new axes and the minimum number of hard pair witnesses."""
from collections import Counter
from functools import cache
from itertools import combinations, product

from audit_low_usefulness import LINES, OLD, RICH, meet, min_balance, population, side
from sixteen_five_outer15 import ORIGIN, deletion_orbits, pivot_profile
from sixteen_five_three_axes15 import three_masks
from sixteen_five_triangle15 import at, rich_on
from sixteen_shared_four_three15 import axis, old_profile, projection
from sixteen_shared_four_two_few15 import roles


@cache
def budget(first, second, p):
    other = set(RICH) - {first, second}
    total = sum(not side(LINES[j], p) for j in other)
    for ray in (first, second):
        multiplicities = Counter(at(ray, j) for j in other)
        multiplicities.pop(None, 0)
        multiplicities.pop(p, 0)
        total += sum(sorted(multiplicities.values(), reverse=True)[:2])
    return total + 6 + int(all(side(LINES[t], ORIGIN) for t in (first, second)))


def forced_axis(q, indices, arms, rays):
    anchors = [OLD[q]]
    for slot in range(3):
        carriers = [LINES[i] for i, j in zip(arms, indices) if j == slot]
        if slot < 2:
            carriers.append(LINES[rays[slot]])
        if len(carriers) < 2:
            continue
        point = meet(carriers[0], carriers[1])
        if point is None or any(side(line, point) for line in carriers):
            return None
        anchors.append(point)
    value = axis(tuple(anchors))
    assert value is not None
    return value


def geometry(dead, rays, arms, hard_on_axes, counts):
    p = at(*rays)
    assert all(side(LINES[i], p) for i in arms)
    old, _ = old_profile(dead)
    pivots = tuple(i for i in range(21) if hard_on_axes & (1 << i))
    assert len(pivots) == 2
    for q1, q2 in (pivots, pivots[::-1]):
        for left in product(range(3), repeat=len(arms)):
            u = forced_axis(q1, left, arms, rays)
            if not u or not side(u, p) or sum(not side(u, x) for x in old) != 1:
                continue
            for right in product(range(3), repeat=len(arms)):
                if any(i == j < 2 for i, j in zip(left, right)):
                    continue
                v = forced_axis(q2, right, arms, rays)
                if not v or not side(v, p) or sum(not side(v, x) for x in old) != 1:
                    continue
                fixed = [p, meet(u, v), *projection(u, rays), *projection(v, rays)]
                if None in fixed or len(set(fixed)) != 6:
                    continue
                moving = []
                for carrier, slots in ((u, left), (v, right)):
                    held = [arm for arm, j in zip(arms, slots) if j == 2]
                    if held:
                        fixed.append(meet(carrier, LINES[held[0]]))
                    else:
                        moving.append(carrier)
                if None in fixed or len(set(fixed)) != len(fixed):
                    continue
                if any(sum(not side(LINES[i], x) for x in fixed) != 2 for i in arms):
                    continue
                counts['located with free points', len(moving)] += 1
                assert min_balance(old+tuple(fixed)) + len(moving) <= 2


def process(dead, hard, rows, pairs, triples, counts):
    doubles = {i: tuple(m for m in ms if population(m) == 2) for i, ms in triples.items()}
    rich = [i for i in RICH if i in rows]

    @cache
    def options(i, p, r, mask):
        best = {}
        for covered, exterior, unknown in roles(i, rows, hard, (p,), r):
            if not mask & ~covered:
                best[exterior] = max(best.get(exterior, -1), unknown)
        return tuple(best.items())

    arm_count = (population(hard)-6)//2
    for arms in combinations((i for i, mask in pairs.items() if population(mask) == 2), arm_count):
        arm_union = 0
        for i in arms:
            arm_union |= pairs[i]
        if population(arm_union) != 2*arm_count:
            continue
        eligible = [(i, m) for i, ms in doubles.items() if i not in arms
                    for m in ms if not m & arm_union]
        for (l, ml), (k, mk) in combinations(eligible, 2):
            if l == k or ml & mk:
                continue
            p = at(l, k)
            if p is None:
                continue
            counts['coarse', arm_count] += 1
            if not (rich_on(p) - {l, k}) and max(len(rows[l][0]), len(rows[k][0])) <= 3:
                continue
            counts['possible exterior pivot', arm_count] += 1
            limit = budget(l, k, p)
            states = {(0, 0): 0}
            for i, r, m in [(l, 3, ml), (k, 3, mk)] + [(a, 2, pairs[a]) for a in arms]:
                nxt = {}
                for (cost, exterior), n in states.items():
                    for e, x in options(i, p, r, m):
                        key = cost + (r if i in arms else 0), exterior | e
                        nxt[key] = max(nxt.get(key, -1), n+x)
                states = nxt
            for i in rich:
                if i in (l, k, *arms):
                    continue
                nxt = states.copy()
                for r in (1, 2):
                    for e, x in options(i, p, r, 0):
                        if e or x:
                            for (cost, exterior), n in states.items():
                                if cost+r <= limit:
                                    key = cost+r, exterior | e
                                    nxt[key] = max(nxt.get(key, -1), n+x)
                states = nxt
            if any(e and cost <= limit and n >= 5 for (cost, e), n in states.items()):
                counts['role templates', arm_count] += 1
                geometry(dead, (l, k), arms, hard & ~(arm_union | ml | mk), counts)


def main():
    counts = Counter()
    for dead in deletion_orbits():
        hard, rows, pairs, _ = pivot_profile(dead)
        process(dead, hard, rows, pairs, three_masks(hard, rows), counts)
    print(sorted(counts.items()))


if __name__ == '__main__':
    main()
