"""A sole useful four-new line through one published point."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cache, lru_cache
from itertools import combinations, product

from audit_low_usefulness import LINES, OLD, OLD_SET, bits, cross, meet, population, side
from seven_five_collinear15 import evaluate, raw_cross
from seven_general15 import DELETIONS, pivot_profile, samples_on_line

OLD_LINES = frozenset(LINES)


@cache
def bundles(remaining, groups):
    if not remaining or not groups:
        return ((),) if len(remaining) == groups == 0 else ()
    if not groups <= len(remaining) <= 3*groups:
        return ()
    out = []
    for n in range(3):
        for partners in combinations(remaining[1:], n):
            head = (remaining[0],)+partners
            tail = tuple(i for i in remaining if i not in head)
            out.extend((head,)+rest for rest in bundles(tail, groups-1))
    return tuple(out)


@cache
def outsiders(trans, off_edges):
    out = set()
    partitions = list(bundles(trans, 3))
    if off_edges:
        partitions.extend(groups+((),) for groups in bundles(trans, 2))
    for groups in partitions:
        for incident in product(tuple(combinations(range(3), 2)), repeat=len(off_edges)):
            if len(set(incident)) != len(off_edges):
                continue
            fixed, moving = [], []
            for j, group in enumerate(groups):
                group += tuple(i for i, endpoints in zip(off_edges, incident) if j in endpoints)
                if not group or len(group) > 3:
                    break
                if len(group) == 1:
                    moving.append(LINES[group[0]])
                    continue
                point = meet(LINES[group[0]], LINES[group[1]])
                if point is None or any(side(LINES[i],point) for i in group[2:]):
                    break
                fixed.append(point)
            else:
                if len(set(fixed)) == len(fixed):
                    out.add((tuple(sorted(fixed)),tuple(sorted(moving))))
    return out


def axes(pivot, trans):
    for i,j in combinations(trans,2):
        anchor = meet(LINES[i], LINES[j])
        if anchor is not None:
            axis = cross(pivot,anchor)
            if axis not in OLD_LINES:
                yield axis


def off_edge_choices(chosen):
    for n in range(8-len(chosen)):
        for edges in combinations(chosen,n):
            yield edges,tuple(i for i in chosen if i not in edges)


def templates(pivot, chosen):
    for off_edges,trans in off_edge_choices(chosen):
        for axis in set(axes(pivot,trans)):
            on = {meet(axis,LINES[i]) for i in trans}
            if None in on or not 2 <= len(on) <= 4:
                continue
            for ext, movable_ext in outsiders(trans,off_edges):
                if any(not side(axis,p) for p in ext):
                    continue
                fixed = tuple(sorted(on | set(ext)))
                moving = ((axis, False),)*(4-len(on))
                moving += tuple((line, True) for line in movable_ext)
                assert len(fixed)+len(moving) == 7
                assert len(moving) <= (3 if len(chosen) == 5 else 2)
                yield axis, fixed, moving


def balanced_line(points, missing=0):
    threshold = 2-missing
    if threshold < 0:
        return False
    for p,q in combinations(points,2):
        line = cross(p,q)
        if abs(sum(side(line,r) for r in points)) <= threshold:
            return True
    return False


@lru_cache(maxsize=4096)
def move_samples(support, fixed, axis, off):
    return tuple(p for p in samples_on_line(support, OLD+fixed)
                 if p not in OLD_SET and p not in fixed and bool(side(axis,p)) == off)


def can_pass(line, score, moving):
    a,b,_ = line
    flex = 0
    for support,_ in moving:
        d,e,f = support
        if a*e != b*d:
            flex += 1
        else:
            p = (-f,0,d) if d else (0,-f,e)
            score += side(line,p)*(1 if p[2]>0 else -1)
    return abs(score)+flex >= 3


def passes(old, pivot, axis, fixed, moving):
    base = old+fixed
    coordinate = 0 if axis[1] else 1
    known_rays = [p[coordinate]*pivot[2] - pivot[coordinate]*p[2]
                  for p in fixed if not side(axis,p)]
    if known_rays and min(known_rays) < 0 < max(known_rays):
        return False
    off = sum(on_other_side for _,on_other_side in moving)
    if 3 not in {abs(sum(side(axis,p) for p in base)+2*j-off) for j in range(off+1)}:
        return False
    if not moving:
        return not balanced_line(base)
    if balanced_line(base, len(moving)):
        return False
    rows = []
    for line in sorted({cross(p,q) for p,q in combinations(base,2)}):
        score = sum(side(line,p) for p in base)
        if abs(score) >= 3+len(moving):
            continue
        if not can_pass(line,score,moving):
            return False
        rows.append((line,score))
    samples = [move_samples(support,fixed,axis,off) for support,off in moving]
    if len(moving) == 1:
        return any(not balanced_line(base+(p,)) for p in samples[0])
    vectors = sorted((tuple(set(tuple(side(line,p) for line,_ in rows) for p in group))
                      for group in samples),key=len)
    limit = len(vectors)-1
    last = vectors[-1]
    total = (1 << len(last))-1
    masks = [(i,tuple(bits(j for j,vec in enumerate(last) if abs(delta+a+vec[i]) >= 3)
                      for a in range(-limit,limit+1))) for i,(_,delta) in enumerate(rows)]
    masks.sort(key=lambda item: sum(population(m) for m in item[1]))
    for prefix in product(*vectors[:-1]):
        possible = total
        for i,allowed in masks:
            possible &= allowed[limit + sum(u[i] for u in prefix)]
            if not possible:
                break
        if possible:
            return True
    return False


def pencil(old, pivot, trans, ext, movable_ext):
    x,y,z = pivot
    first, second = (0,z,-y), (-z,0,x)
    target = tuple(LINES[i] for i in trans)
    if any(not side(line,pivot) for line in target):
        return False
    banned = (set(OLD)-{pivot}) | set(ext)
    banned.update(p for l,m in combinations(target,2) if (p:=meet(l,m)) is not None)
    invalid = {Fraction(-evaluate(first,p),slope) for p in banned if (slope:=evaluate(second,p))}
    fixed = old+ext
    moving_off, extra_on = len(movable_ext), 4-len(trans)
    assert moving_off <= 1 and extra_on <= 1
    cuts = set(invalid)
    motion = [tuple(raw_cross(axis,line) for axis in (first,second)) for line in target]
    for u,v in motion:
        if v[2]:
            cuts.add(Fraction(-u[2],v[2]))
        if (slope:=v[0]*z-x*v[2]):
            cuts.add(Fraction(x*u[2]-u[0]*z,slope))

    def legal_hits(t):
        if t in invalid:
            return None
        axis = second if t is None else tuple(t.denominator*a+t.numerator*b for a,b in zip(first,second))
        hits = tuple(meet(axis,line) for line in target)
        if None in hits or len(set(hits)) != len(hits) or set(ext).intersection(hits):
            return None
        col = 1 if t is None else 0
        distances = [p[col]*z-pivot[col]*p[2] for p in hits]
        if min(distances) <= 0 <= max(distances):
            return None
        offset = sum(side(axis,p) for p in fixed)
        if 3 not in {abs(offset+2*j-moving_off) for j in range(moving_off+1)}:
            return None
        return hits

    cuts = sorted(cuts)
    intervals = [
        (a,b) for a,b,t in [(None,cuts[0],cuts[0]-1), (cuts[-1],None,cuts[-1]+1)]
        + [(u,v,(u+v)/2) for u,v in zip(cuts,cuts[1:])] if legal_hits(t) is not None
    ]
    boundary = [t for t in cuts if legal_hits(t) is not None]
    if all(evaluate(second,p) for p in banned) and legal_hits(None) is not None:
        boundary.append(None)
    if not intervals and not boundary:
        return False

    rows = tuple((line,d) for line in sorted({cross(p,q) for p,q in combinations(fixed,2)})
                 if abs(d:=sum(side(line,p) for p in fixed)) < 3+len(trans)+moving_off+extra_on)
    if moving_off:
        vectors = {tuple(side(line,p) for line,_ in rows) for p in samples_on_line(movable_ext[0],OLD+ext)
                   if p not in OLD_SET and p not in ext}
    fine = sorted({Fraction(-evaluate(eq,u),slope) for eq,_ in rows for u,v in motion
                   if (slope:=evaluate(eq,v))})
    values = list(boundary)
    for a,b in intervals:
        inside = [t for t in fine if (a is None or a<t) and (b is None or t<b)]
        low = a if a is not None else (inside[0]-2 if inside else b-2)
        high = b if b is not None else (inside[-1]+2 if inside else a+2)
        values.extend(inside)
        chain = [low,*inside,high]
        values.extend((u+v)/2 for u,v in zip(chain,chain[1:]))
    for t in values:
        hits = legal_hits(t)
        assert hits is not None
        scores = tuple(delta+sum(side(line,p) for p in hits) for line,delta in rows)
        if moving_off:
            if any(all(abs(s+shift)+extra_on >= 3 for s,shift in zip(scores,vector)) for vector in vectors):
                return True
        elif all(abs(score)+extra_on >= 3 for score in scores):
            return True
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choices = parser.add_mutually_exclusive_group()
    choices.add_argument("--at-least-six", action="store_true",
                         help="restrict to the branch with at least six pair lines")
    choices.add_argument("--only-five", action="store_true",
                         help="restrict to the branch with five pair lines")
    args = parser.parse_args()
    minimum = 6 if args.at_least_six else 5
    needed = {}
    for dead in DELETIONS:
        hard,pair,_ = pivot_profile(dead)
        size = population(hard)
        if size not in (11,13,15):
            continue
        old = tuple(p for i,p in enumerate(OLD) if i not in dead)
        for q in (range(minimum,8) if not args.only_five else (5,)):
            if 2*q+1 < size:
                continue
            for chosen in combinations(pair,q):
                left = hard
                for j in chosen:
                    left &= ~pair[j]
                if population(left) == 1:
                    pivots = (OLD[left.bit_length()-1],)
                elif not left and q == 6:
                    pivots = tuple(p for i,p in enumerate(OLD) if hard & (1<<i))
                else:
                    continue
                for pivot in pivots:
                    needed.setdefault((pivot,chosen),[]).append((dead,old))
    print("minimum pair supports",minimum,flush=True)
    print("old-pivot/support choices",len(needed),flush=True)
    counts, survivors = Counter(), Counter()
    for (pivot,chosen), deletions in needed.items():
        for axis,fixed,moving in set(templates(pivot,chosen)):
            counts[len(chosen),len(moving)] += 1
            for dead,old in deletions:
                if passes(old,pivot,axis,fixed,moving):
                    survivors[len(chosen),len(moving)] += 1
                    print("unresolved",dead,chosen,axis,fixed,moving,flush=True)
        if len(chosen) != 5:
            continue
        for off_edges,trans in off_edge_choices(chosen):
            if not off_edges:
                continue
            for fixed,moving in outsiders(trans,off_edges):
                for dead,old in deletions:
                    counts[5,"pencil"] += 1
                    if pencil(old,pivot,trans,fixed,moving):
                        survivors[5,"pencil"] += 1
                        print("unresolved pencil",dead,chosen,pivot,trans,fixed,moving,flush=True)
    print("templates by pair supports and movable points",sorted(counts.items(),key=str))
    print("templates surviving determined-fixed-line tests",sorted(survivors.items(),key=str))
    assert not survivors


if __name__ == "__main__":
    main()
