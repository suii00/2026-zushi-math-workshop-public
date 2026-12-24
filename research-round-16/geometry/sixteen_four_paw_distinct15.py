"""Four distinct axial hits of triangle-plus-pendant supports."""
import argparse
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations

from audit_low_usefulness import LINES,OLD,OLD_SET,RICH,bits,cross,meet,min_balance,side
from seven_general15 import samples_on_line
from sixteen_disjoint_four_census15 import auxiliary_roles
from sixteen_disjoint_rich_four15 import rich_four_roles,rows_with_single_old
from sixteen_four_collinear_outside15 import (ALL,arm_margin,axis_at,fixed_cuts,intervals,
                                             keep_high,mask_indices,old_bounds,parallel,slope)
from sixteen_four_five_triples15 import DELETIONS,old_masks
from sixteen_four_one_short15 import short_three
from sixteen_general_bound15 import ORIGIN,deletion_rows,hard_with_origin
from sixteen_many_short_four15 import incidence_groups
from sixteen_slim_minimum15 import deletion_orbits
from sixteen_two_slim15 import SLIM,rare_crossings,rich_through


@cache
def carrier_anchors():
    rare = rare_crossings()
    options = {}
    for i in SLIM:
        anchors = {meet(LINES[i],LINES[j]) for j in RICH}-{None}
        local = {}
        for p in anchors:
            degree = 1+int(rare.get(i)==p)
            for q in OLD:
                line = cross(p,q)
                if line!=LINES[i]:
                    local[line] = degree
        options[i] = local
    return options,rare


def outside_graphs(rich):
    supports = tuple(sorted((*SLIM,*RICH))) if rich else SLIM
    through = defaultdict(set)
    for i,j in combinations(supports,2):
        if p := meet(LINES[i],LINES[j]):
            through[p].update((i,j))
    for center,axes in through.items():
        for group in combinations(sorted(axes),3):
            rich_used = sum(i in RICH for i in group)
            if not 0<=rich-rich_used<=1:
                continue
            for tail in group:
                a,b = (i for i in group if i!=tail)
                for base in (RICH if rich>rich_used else SLIM):
                    if base in group:
                        continue
                    p,q = meet(LINES[a],LINES[base]),meet(LINES[b],LINES[base])
                    if p is None or q is None or p==q:
                        continue
                    yield (center,p,q),(a,b,base,tail)


def inner_points(axis,arms):
    points = tuple(cross(axis,LINES[i]) for i in arms)
    return points if all(p and p[2] and p not in OLD_SET for p in points) and len(set(points))==4 else None


def required_axial(outside,arms,rich,minimum):
    _,rare = carrier_anchors()
    tail = arms[-1]
    if tail in RICH:
        capacity = 2+int(not side(LINES[tail],ORIGIN) and ORIGIN not in outside)
    else:
        capacity = 1+int(tail in rare and rare[tail] not in outside)
    return minimum-sum(len(rich_through(p)) for p in outside)-capacity-rich


def completions(outside,arms,initial,rich,needed):
    if rich:
        from sixteen_four_cycle_one_rich_distinct15 import options as mixed_options
        options,_ = mixed_options()
    else:
        options,_ = carrier_anchors()
    candidates = Counter()
    for i in arms:
        candidates.update(options[i])
    for axis,incidences in candidates.items():
        if incidences<needed or any(not side(axis,p) for p in outside):
            continue
        if sum(not side(axis,p) for p in OLD)>2:
            continue
        inner = inner_points(axis,arms)
        if inner is None:
            continue
        fixed = (*outside,*inner)
        mask = initial
        for i in arms:
            mask &= arm_margin(i,sum(side(LINES[i],p) for p in fixed),int(i!=arms[-1]))
            if not mask:
                break
        if not mask:
            continue
        shift = sum(side(axis,p) for p in outside)
        masks = old_masks(axis)
        mask &= keep_high(*masks,shift-1) | keep_high(*masks,shift+1)
        if mask:
            yield fixed,mask


def minimum_rich_census(origin=False,slim_count=4,lower=6):
    checked = 0
    for dead in deletion_orbits():
        hard,short_rows = deletion_rows(dead)
        rows = rows_with_single_old(dead,short_rows)
        if origin:
            hard = hard_with_origin(short_rows,((1 << len(OLD))-1)^bits(dead))
        roles = tuple(rich_four_roles(rows,hard,origin,allow_three=True))
        extra = auxiliary_roles(rows,hard,origin)
        limits = {(0,slim_count):lower-1-origin,(1,slim_count):lower-1-origin}
        assert not incidence_groups(roles,short_three(rows,hard,origin),extra,hard,origin,limits)
        checked += 1
    return checked


def unanchored(outside,arms,initial,rich,minimum):
    tail = arms[-1]
    residual = minimum-rich-sum(len(rich_through(p)) for p in outside)
    assert residual>=2,(outside,arms,residual)
    options = {meet(LINES[tail],LINES[j]) for j in RICH if j!=tail}-{None,*outside}
    for endpoint in options:
        if len(rich_through(endpoint))<residual or any(not side(LINES[i],endpoint) for i in arms[:-1]):
            continue
        external = (*outside,endpoint)
        for old_point in OLD:
            if any(not side(LINES[i],old_point) for i in arms):
                continue
            cuts = {slope(old_point,q) for q in (*OLD,*external)}
            cuts.update(parallel(LINES[i]) for i in arms)
            cuts.update(fixed_cuts(old_point,external,arms))
            for _,_,value in (*intervals(cuts),(None,None,None)):
                axis = axis_at(old_point,value)
                if any(not side(axis,p) for p in external) or sum(not side(axis,p) for p in OLD)>2:
                    continue
                inside = inner_points(axis,arms)
                if inside is None:
                    continue
                fixed = (*external,*inside)
                mask = initial
                for i in arms:
                    mask &= arm_margin(i,sum(side(LINES[i],p) for p in fixed),0)
                    if not mask:
                        break
                if mask:
                    mask &= keep_high(*old_masks(axis),sum(side(axis,p) for p in external))
                if mask:
                    yield fixed,mask


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--one-rich',action='store_true')
    parser.add_argument('--rich-arms',type=int,choices=(2,3),default=0)
    args = parser.parse_args()
    rich = int(args.one_rich) or args.rich_arms
    minimum = 2*rich+6
    slim = 4-rich
    checked = minimum_rich_census(False,slim,minimum)
    if rich:
        checked += minimum_rich_census(True,slim,minimum)
        print('deletion/origin orbits and minimum rich incidences',checked,minimum,flush=True)
    else:
        print('deletion orbits with at least six necessary rich incidences',checked,flush=True)
    counts = Counter()
    unresolved = []
    for outside,arms in outside_graphs(rich):
        counts['outside graphs'] += 1
        shifts = tuple(sum(side(LINES[i],p) for p in outside) for i in arms)
        initial = ALL
        for i,d in zip(arms,shifts):
            missing_off = 5-(3-sum(not side(LINES[i],p) for p in outside))
            initial &= arm_margin(i,d,missing_off)
        if not initial:
            continue
        counts['graphs passing necessary independent triple margins'] += 1
        needed = required_axial(outside,arms,rich,minimum)
        if needed<=0:
            counts['graphs allowing no extra axial rich incidence'] += 1
            for fixed,mask in unanchored(outside,arms,initial,rich,minimum):
                counts['continuous-axis templates passing necessary margins'] += 1
                for index in mask_indices(mask):
                    old = tuple(p for i,p in enumerate(OLD) if not DELETIONS[index] & (1 << i))
                    if min_balance(old+fixed)>=3:
                        unresolved.append((index,arms,fixed))
        for fixed,mask in completions(outside,arms,initial,rich,max(1,needed)):
            counts['fixed placements passing necessary support margins'] += 1
            for i,line in enumerate(LINES):
                mask &= old_bounds(i,sum(side(line,p) for p in fixed))
                if not mask:
                    break
            for index in mask_indices(mask):
                counts['deletion placements after old-line bounds'] += 1
                old = tuple(p for i,p in enumerate(OLD) if not DELETIONS[index] & (1 << i))
                if min_balance(old+fixed)<=1:
                    continue
                counts['deletion placements after fixed-line bounds'] += 1
                for p in samples_on_line(LINES[arms[-1]],OLD+fixed):
                    if p not in OLD_SET and p not in fixed and min_balance(old+fixed+(p,))>=3:
                        unresolved.append((index,arms,fixed,p))
                        break
    print(dict(counts))
    print('unresolved',len(unresolved),unresolved[:10])
    assert not unresolved


if __name__=='__main__':
    main()
