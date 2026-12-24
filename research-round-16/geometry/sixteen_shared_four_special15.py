"""Two ordinary hard pair supports and one through the outsider of two shared fours."""
from functools import cache
from itertools import combinations

from audit_low_usefulness import LINES, OLD, RICH, cross, meet, side
from shared_four_placements15 import DeletionScreen, located, slots, sweep_pencil
from sixteen_five_triangle15 import at, rich_on
from sixteen_shared_four_arms15 import ORIGINAL, hit
from sixteen_shared_four_three15 import axis


@cache
def first_axes(assignment):
    anchors = tuple(q for key, q in assignment if key == 'point')
    u = axis(anchors)
    if u is not None:
        return (u,) if u else ()
    assert len(anchors) == 1
    return tuple({cross(anchors[0], o) for o in OLD})


def placements(p, rays, special, arms, position):
    result = set()
    for left in slots(arms, rays, special if position == 0 else None):
        for u in first_axes(left):
            if not side(u, p) or all(side(u, o) for o in OLD):
                continue
            au, fu = located(u, left)
            if not au:
                continue
            x = hit(u, special) if position == 2 else None
            if position == 2 and (x is None or x in au):
                continue
            for right in slots(arms, rays, special if position == 1 else None):
                anchors = tuple(q for kind, q in right if kind == 'point') + ((x,) if x else ())
                if len(set(anchors)) != len(anchors):
                    continue
                v = axis(anchors)
                if v == ():
                    continue
                if v is None:
                    assert len(anchors) == 1
                    q = anchors[0]
                    if q == p or not side(u, q):
                        continue
                    carriers = tuple(LINES[i] for kind, i in right if kind == 'line') + (u,)
                    if all(side(line, q) for line in carriers):
                        result.add(('pencil', u, right, left, tuple(sorted(au)), fu))
                    continue
                if u == v or (u in ORIGINAL and v in ORIGINAL) or not side(v, p):
                    continue
                center = meet(u, v)
                if center is None or (x and x != center):
                    continue
                bv, fv = located(v, right)
                if not bv or set(au) & set(bv) or center in (*au, *bv):
                    continue
                fresh = tuple(sorted((*au, *bv, center, p)))
                if any(sum(not side(LINES[i], q) for q in fresh) != 2 for i in (*arms, special)):
                    continue
                moving = ((u,) if fu else ()) + ((v,) if fv else ())
                result.add(('fixed', u, v, fresh, moving))
    return result


def main():
    screen = DeletionScreen()
    for rays in combinations(range(len(LINES)), 2):
        p = at(*rays)
        if p is None:
            continue
        for special in rich_on(p) - set(rays):
            for arms in combinations([i for i in RICH if i not in (*rays, special)], 2):
                required = (*arms, special)
                for position in range(3):
                    for job in placements(p, rays, special, arms, position):
                        if job[0] == 'fixed':
                            _, u, v, fresh, free = job
                            screen.stats['fixed axes', len(free)] += 1
                            screen.check(rays, required, fresh, free, 'fixed')
                        else:
                            _, u, right, _, left, free = job
                            screen.stats['real pencils', free] += 1
                            sweep_pencil(screen, rays, required, u, right, left, free)
    print(sorted(screen.stats.items(), key=str))


if __name__ == '__main__':
    main()
