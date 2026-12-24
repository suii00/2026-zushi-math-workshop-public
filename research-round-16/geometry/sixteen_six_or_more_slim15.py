"""Rule out six or more selected slim triples by their exterior concurrences."""
from collections import Counter, defaultdict
from itertools import combinations

from audit_low_usefulness import (BASE, LINES, OLD, OLD_SET, OLD_SIGNS, ON, bits,
                                  meet, min_balance, population, side)
from seven_general15 import samples
from sixteen_general_placements15 import placements
from sixteen_two_slim15 import SLIM


def concurrences():
    hits = defaultdict(set)
    for i,j in combinations(SLIM,2):
        if p := meet(LINES[i],LINES[j]):
            hits[p].update((i,j))
    assert all(len(t)<=3 for t in hits.values())
    return {p:frozenset(t) for p,t in hits.items() if len(t)==3}


def can_share_axes(triples,points,axes):
    masks = tuple(bits(t) for t in triples.values())

    def visit(start,left,used):
        if not left:
            return True
        for i in range(start,len(masks)-left+1):
            union = used | masks[i]
            if population(union)<=axes and visit(i+1,left-1,union):
                return True
        return False

    return visit(0,points,0)


def axis_groups(triples):
    groups = set()
    for a,b in combinations(triples.values(),2):
        union = a | b
        if len(union)==6:
            groups.add(tuple(sorted(union)))
        elif len(union)==5:
            groups.update(tuple(sorted(union | {i})) for i in SLIM if i not in union)
    return sorted(groups)


def layouts(groups,triples):
    for lines in groups:
        cuts = {p for p,t in triples.items() if t.issubset(lines)}
        assert 2<=len(cuts)<=3
        old_needed = bits(set(j for i in lines for j in ON[i]))
        for n in (2,3):
            for anchors in combinations(sorted(cuts),n):
                demand = {i:3-sum(i in triples[p] for p in anchors) for i in lines}
                movable = tuple(i for i,d in demand.items() if d>0) if n==3 else (None,)
                for moving in movable:
                    rest = tuple((i,d-(i==moving)) for i,d in demand.items() if d>(i==moving))
                    for fixed in placements(rest,cuts):
                        points = tuple(sorted((*anchors,*fixed)))
                        assert len(set(points))+int(moving is not None)==8
                        assert all(sum(not side(LINES[i],p) for p in points)+(i==moving)==3
                                   for i in lines)
                        yield lines,old_needed,points,moving


def possible_deletions(lines,required,points,moving):
    rows = []
    for i in lines:
        shift = BASE[i]+sum(side(LINES[i],p) for p in points)
        plus = bits(j for j,s in enumerate(OLD_SIGNS) if s[i]>0)
        minus = bits(j for j,s in enumerate(OLD_SIGNS) if s[i]<0)
        target = (3,) if moving is None or moving==i else (2,4)
        rows.append((shift,plus,minus,target))
    optional = tuple(j for j in range(len(OLD)) if not required & (1 << j))
    for dead in combinations(optional,5):
        mask = bits(dead)
        if all(abs(shift-population(mask & plus)+population(mask & minus)) in target
               for shift,plus,minus,target in rows):
            yield dead


def possible_counterexample(old,points,moving,lines):
    fixed = old+points
    if min_balance(fixed)+int(moving is not None)<=2:
        return False
    if moving is None:
        return True
    for p in samples(moving,OLD+points):
        if p in OLD_SET or p in points or any(not side(LINES[i],p) for i in lines if i!=moving):
            continue
        if min_balance(fixed+(p,))>=3:
            return True
    return False


def main():
    triples = concurrences()
    assert len(triples)==48
    assert not can_share_axes(triples,4,6)
    assert not can_share_axes(triples,5,7)
    assert not can_share_axes(triples,6,8)
    print("exterior triple concurrences",len(triples))
    groups = axis_groups(triples)
    print("six-axis groups",len(groups),flush=True)
    templates,deletions = Counter(),Counter()
    for lines,required,points,moving in layouts(groups,triples):
        key = population(required),int(moving is not None)
        templates[key] += 1
        for dead in possible_deletions(lines,required,points,moving):
            deletions[key] += 1
            old = tuple(p for j,p in enumerate(OLD) if j not in dead)
            assert not possible_counterexample(old,points,moving,lines), (lines,dead,points,moving)
    print("templates by required old count and number of movers",sorted(templates.items()))
    print("passing slim line imbalances",sorted(deletions.items()))


if __name__=="__main__":
    main()
