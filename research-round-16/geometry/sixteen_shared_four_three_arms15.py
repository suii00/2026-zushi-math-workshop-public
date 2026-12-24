"""Two shared four-new axes, two selected triples and three ordinary hard supports."""
from functools import cache
from itertools import combinations

from audit_low_usefulness import LINES, OLD, RICH, cross, meet, side
from shared_four_placements15 import DeletionScreen, slots, sweep_pencil
from sixteen_five_triangle15 import at
from sixteen_shared_four_arms15 import ORIGINAL, RICH_HITS, hit, ray_pairs
from sixteen_shared_four_three15 import axis


@cache
def old_axes(i):
    return {cross(o, p) for o in OLD for p in RICH_HITS[i]}


@cache
def second_axes(arms, rays):
    result = set()
    for assignment in slots(arms, rays):
        anchors = tuple(q for kind, q in assignment if kind == 'point')
        v = axis(anchors)
        if v:
            result.add(('fixed', v))
        elif v is None:
            assert len(anchors) == 1
            result.add(('pencil', assignment))
    return result


def rays_from(u, hits, arms):
    if len(hits) > 1:
        return ray_pairs(u, hits, arms)
    # Three rich lines coincide only at O, through which these are the only old secants.
    q, = hits
    assert all(i in arms for i, line in enumerate(LINES) if not side(line, q))
    eligible = [i for i in range(len(LINES)) if i not in arms and hit(u, i)]
    return [(a, b) for a, b in combinations(eligible, 2) if at(a, b) and hit(u, a) != hit(u, b)]


def main():
    screen = DeletionScreen()
    for arms in combinations(RICH, 3):
        candidates = set.union(*(old_axes(i) for i in arms)) - {LINES[i] for i in arms}
        for u in candidates:
            hits = {hit(u, i) for i in arms}
            if None in hits:
                continue
            for rays in rays_from(u, hits, arms):
                p = at(*rays)
                if not side(u, p) or any(not side(LINES[i], p) for i in arms):
                    continue
                left = hits | {hit(u, i) for i in rays}
                if len(left) > 3:
                    continue
                for kind, v in second_axes(arms, rays):
                    if kind == 'pencil':
                        q, = (q for key, q in v if key == 'point')
                        if q in left or q == p or not side(u, q):
                            continue
                        assert len(left) == 3
                        screen.stats['real pencils'] += 1
                        sweep_pencil(screen, rays, arms, u, v, tuple(sorted(left)), 0)
                        continue
                    if u == v or (u in ORIGINAL and v in ORIGINAL) or not side(v, p):
                        continue
                    x = meet(u, v)
                    right = {hit(v, i) for i in (*arms, *rays)}
                    if x is None or None in right or len(right) > 3 or left & right or x in (left | right):
                        continue
                    fresh = tuple(sorted(left | right | {p, x}))
                    free = tuple(line for line, hits in ((u, left), (v, right)) if len(hits) == 2)
                    screen.stats['fixed axes', len(free)] += 1
                    screen.check(rays, arms, fresh, free, 'fixed')
    print(sorted(screen.stats.items(), key=str))


if __name__ == '__main__':
    main()
