"""Cycle with one rich and three slim triple arms and four distinct axial hits."""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations

from audit_low_usefulness import LINES,OLD,RICH,cross,meet,min_balance,side
from sixteen_four_collinear_outside15 import ALL,arm_margin,keep_high,mask_indices
from sixteen_four_cycle_distinct15 import nonrich_anchors
from sixteen_four_five_triples15 import DELETIONS,old_masks
from sixteen_four_paw_distinct15 import inner_points,minimum_rich_census
from sixteen_general_bound15 import ORIGIN
from sixteen_two_slim15 import SLIM,rich_through


@cache
def options():
    slim,rare = nonrich_anchors()
    append = dict(slim)
    for i in RICH:
        rich = {}
        for j in RICH:
            if i!=j and (p := meet(LINES[i],LINES[j])):
                for q in OLD:
                    axis = cross(p,q)
                    if sum(not side(axis,r) for r in OLD)<=2:
                        rich[axis] = len(rich_through(p))-1
        append[i] = rich
    return append,rare


@cache
def pair_axes(a,b):
    rows,_ = options()
    return rows[a].keys() & rows[b].keys()


def outer_cycles():
    anchors,rare = options()
    normal = tuple(i for i in SLIM if i not in rare)
    samples = set()
    for a,b in combinations(normal,2):
        if (p := meet(LINES[a],LINES[b])) and rich_through(p):
            samples.update(tuple(sorted((a,b,c))) for c in normal if c not in (a,b))
    for a in rare:
        samples.update(tuple(sorted((a,b,c))) for b,c in combinations(SLIM,2) if a not in (b,c))
    origin_only = defaultdict(set)
    for axis in {cross(p,ORIGIN) for p in OLD}:
        slim = tuple(i for i in normal if axis in anchors[i])
        for three in combinations(slim,3):
            origin_only[three].add(axis)
    for group in sorted(samples | origin_only.keys()):
        for h in RICH:
            for j in group:
                i,k = (a for a in group if a!=j)
                points = tuple(meet(LINES[a],LINES[b]) for a,b in ((h,i),(i,j),(j,k),(k,h)))
                if None in points or len(set(points))!=4:
                    continue
                outside = sum(len(rich_through(p)) for p in points)
                if outside+6+sum(i in rare for i in group)<8:
                    continue
                yield (h,i,j,k),points,7-outside


def candidate_axes(arms,need):
    rows,_ = options()
    possible = set().union(*(pair_axes(a,b) for a,b in combinations(sorted(arms),2)))
    if need<=2:
        possible.update(axis for i in arms for axis,n in rows[i].items() if n>=need)
    return (axis for axis in possible if sum(rows[i].get(axis,0) for i in arms)>=need)


def evaluate(cycles):
    counts = Counter()
    unresolved = []
    for arms,points,need in cycles:
        assert need>0
        counts['outside cycles'] += 1
        eligible = ALL
        shift = tuple(sum(side(LINES[i],p) for p in points) for i in arms)
        for i,d in zip(arms,shift):
            eligible &= arm_margin(i,d,3)
            if not eligible:
                break
        if not eligible:
            continue
        counts['cycles with eligible deletions'] += 1
        for axis in candidate_axes(arms,need):
            if any(not side(axis,p) for p in points):
                continue
            inside = inner_points(axis,arms)
            if inside is None:
                continue
            mask = eligible
            for i,d in zip(arms,shift):
                mask &= arm_margin(i,d+sum(side(LINES[i],p) for p in inside),0)
                if not mask:
                    break
            if not mask:
                continue
            mask &= keep_high(*old_masks(axis),sum(side(axis,p) for p in points))
            if not mask:
                continue
            counts['fixed placements passing all five support margins'] += 1
            for index in mask_indices(mask):
                counts['deletion placements after margins'] += 1
                old = tuple(p for j,p in enumerate(OLD) if not DELETIONS[index] & (1 << j))
                if min_balance(old+points+inside)>=3:
                    unresolved.append((index,axis,arms,points,inside))
    print(dict(counts))
    print('unresolved',len(unresolved),unresolved[:10])
    assert not unresolved


def main():
    checked = minimum_rich_census(False,3,8)+minimum_rich_census(True,3,8)
    print('deletion/origin orbits with at least eight necessary rich incidences',checked,flush=True)
    evaluate(outer_cycles())


if __name__=='__main__':
    main()
