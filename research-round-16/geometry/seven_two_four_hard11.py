"""Two four-new lines with at least one unsupported axis, hard-pivot count eleven."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations

from audit_low_usefulness import LINES, OLD, bits, cross, meet, min_balance, population, side
from seven_five_collinear15 import evaluate, raw_cross
from seven_general15 import DELETIONS, pivot_profile, possible

ORIGIN = (0, 0, 1)
OLD_LINES = frozenset(LINES)


@cache
def endpoint_groups(indices):
    if not indices:
        return ((),)
    out = []
    for n in range(3):
        for partners in combinations(indices[1:], n):
            group = (indices[0],)+partners
            other = tuple(i for i in indices if i not in group)
            if not partners:
                endpoint = None, group[0]
            else:
                point = meet(LINES[group[0]], LINES[group[1]])
                if point is None or any(side(LINES[i], point) for i in group[2:]):
                    continue
                endpoint = point, None
            out.extend((endpoint,)+tail for tail in endpoint_groups(other) if len(tail) < 3)
    return tuple(out)


def bare_axes(points):
    """Known point plus any published point, for an axis with exactly one of A."""
    for p in OLD:
        axis = cross(p, points)
        if axis not in OLD_LINES:
            yield axis


def full_axis(old_axis, other_axis, existing, group):
    join = meet(old_axis, other_axis)
    if join is None:
        return None
    endpoints = tuple(p if p is not None else meet(other_axis, LINES[i]) for p, i in group)
    if None in endpoints:
        return None
    points = (join,) + existing + endpoints
    if len(set(points)) == len(points):
        return tuple(sorted(points))


def old_pivot_capacity(dead, axis, hard):
    if axis not in OLD_LINES:
        return hard & bits(i for i,p in enumerate(OLD) if not side(axis,p))
    on = [i for i,p in enumerate(OLD) if i not in dead and not side(axis,p)]
    score = sum(side(axis,p) for i,p in enumerate(OLD) if i not in dead)
    return hard & bits(on[k] for k in possible(len(on), score, 4))


def check_fixed_axis_pair(old, fixed, axis):
    if len(fixed) == 7:
        return min_balance(old+fixed) >= 3
    assert len(fixed) == 6
    a,b,c = axis
    px,py = (Fraction(-c,a), Fraction(0)) if a else (Fraction(0), Fraction(-c,b))
    points = OLD+fixed
    cuts = sorted({-(u*px+v*py+w)/(u*b-v*a)
                   for u,v,w in {cross(p,q) for p,q in combinations(points,2)} if u*b != v*a})
    samples = [cuts[0]-1, *cuts, cuts[-1]+1]
    samples.extend((u+v)/2 for u,v in zip(cuts,cuts[1:]))
    for t in samples:
        x,y = px+b*t, py-a*t
        den = x.denominator*y.denominator
        point = (int(x*den), int(y*den), den)
        if any(all(a*point[2] == b*q[2] for a,b in zip(q,point)) for q in points):
            continue
        if min_balance(old+fixed+(point,)) >= 3:
            return True
    return False


def pencil_fixed_lines(old, fixed, anchor, targets):
    """Three new points are the intersection of a variable axis with fixed lines."""
    x,y,z = anchor
    first, second = (0,z,-y), (-z,0,x)
    banned = set(OLD) | (set(fixed)-{anchor})
    banned.update(p for l,m in combinations(targets,2) if (p:=cross(l,m)) is not None and p[2])
    banned.discard(anchor)
    invalid = {Fraction(-evaluate(first,p),slope) for p in banned if (slope:=evaluate(second,p))}
    fixed_all = old + fixed
    lines = tuple(sorted({cross(p,q) for p,q in combinations(fixed_all,2)}))
    scores = tuple(sum(side(line,p) for p in fixed_all) for line in lines)
    cuts = set(invalid)
    for target in targets:
        m,n = raw_cross(first,target), raw_cross(second,target)
        if n[2]:
            cuts.add(Fraction(-m[2],n[2]))
        for line in lines:
            if (slope:=evaluate(line,n)):
                cuts.add(Fraction(-evaluate(line,m),slope))
    cuts = sorted(cuts)
    samples = [cuts[0]-1, *cuts, cuts[-1]+1]
    samples.extend((u+v)/2 for u,v in zip(cuts,cuts[1:]))
    if all(evaluate(second,p) for p in banned):
        samples.append(None)
    for t in samples:
        if t in invalid:
            continue
        axis = second if t is None else tuple(t.denominator*a+t.numerator*b for a,b in zip(first,second))
        added = tuple(cross(axis,line) for line in targets)
        if None in added or any(not p[2] for p in added) or len(set(added)) != 3:
            continue
        if all(abs(delta+sum(side(line,p) for p in added)) >= 3 for line,delta in zip(lines,scores)):
            return True
    return False


def main():
    needed = defaultdict(list)
    for dead in DELETIONS:
        hard, pair, _ = pivot_profile(dead)
        if population(hard) != 11:
            continue
        old = tuple(p for i,p in enumerate(OLD) if i not in dead)
        for number in (4,5):
            for chosen in combinations(pair,number):
                left = hard
                for i in chosen:
                    left &= ~pair[i]
                if population(left) <= (4 if number == 4 else 2):
                    needed[chosen].append((dead,old,left))
    counts, final = Counter(), Counter()

    def check(fixed_axis, existing, groups, chosen, expected_pivots):
        anchors = tuple(p for p,_ in groups if p is not None)
        if not anchors or len(set(anchors)) != len(anchors):
            return
        if len(anchors) == 1:
            candidates = set(bare_axes(anchors[0]))
        else:
            axis = cross(*anchors[:2])
            if any(side(axis,p) for p in anchors[2:]) or axis in OLD_LINES:
                return
            candidates = {axis}
        counts[len(chosen),"finite axes"] += len(candidates)
        for axis in candidates:
            if axis == fixed_axis:
                continue
            fixed = full_axis(fixed_axis, axis, existing, groups)
            if fixed is None:
                continue
            for dead,old,left in expected_pivots:
                coverage = old_pivot_capacity(dead,fixed_axis,left) | old_pivot_capacity(dead,axis,left)
                if left & ~coverage:
                    continue
                counts[len(chosen),"finite pivot covers"] += 1
                if check_fixed_axis_pair(old,fixed,axis):
                    final[len(chosen),"finite"] += 1
                    print("finite survivor",dead,chosen,fixed_axis,axis,fixed,flush=True)

        if len(anchors) != 1 or len(groups) != 3 or not side(fixed_axis,anchors[0]):
            return
        target = (fixed_axis,) + tuple(LINES[i] for p,i in groups if p is None)
        if any(not side(line,anchors[0]) for line in target):
            return
        fixed = existing + anchors
        for dead,old,left in expected_pivots:
            if left & ~old_pivot_capacity(dead,fixed_axis,left):
                continue
            counts[len(chosen),"pencil pivot covers"] += 1
            if pencil_fixed_lines(old,fixed,anchors[0],target):
                final[len(chosen),"pencil"] += 1
                print("pencil survivor",dead,chosen,fixed_axis,fixed,target,flush=True)

    for chosen, cases in needed.items():
        groups = endpoint_groups(chosen)
        if len(chosen) == 4:
            for axis in LINES:
                if any(axis == LINES[i] for i in chosen):
                    continue
                known = {meet(axis,LINES[i]) for i in chosen}
                if None in known or len(known) != 3:
                    continue
                for group in groups:
                    check(axis,tuple(sorted(known)),group,chosen,cases)
        else:
            for first in groups:
                anchors = tuple(p for p,_ in first if p is not None)
                if len(anchors) < 2 or len(set(anchors)) != len(anchors):
                    continue
                axis = cross(*anchors[:2])
                if axis in OLD_LINES or any(side(axis,p) for p in anchors[2:]):
                    continue
                known = {p if p is not None else meet(axis,LINES[i]) for p,i in first}
                if None in known or len(known) != 3:
                    continue
                for group in groups:
                    check(axis,tuple(sorted(known)),group,chosen,cases)
    print("bookkeeping counts by transverse count", sorted(counts.items()))
    print("unresolved", sorted(final.items()))
    assert not final


if __name__ == "__main__":
    main()
