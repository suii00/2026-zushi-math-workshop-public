"""Cycle of four slim triple supports with four distinct hits on the short axis."""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations

from audit_low_usefulness import LINES,OLD,meet,min_balance,side
from sixteen_four_collinear_outside15 import ALL,arm_margin,keep_high,mask_indices
from sixteen_four_five_triples15 import DELETIONS,old_masks
from sixteen_four_paw_distinct15 import carrier_anchors,inner_points,minimum_rich_census
from sixteen_two_slim15 import SLIM,rich_through


@cache
def nonrich_anchors():
    rows,rare = carrier_anchors()
    candidates = {l for option in rows.values() for l in option}
    short = {l for l in candidates if sum(not side(l,p) for p in OLD)<=2}
    return {i:{l:n for l,n in options.items() if l in short} for i,options in rows.items()},rare


@cache
def pair_axes(a,b):
    options,_ = nonrich_anchors()
    return options[a].keys() & options[b].keys()


def arm_cycles():
    _,rare = nonrich_anchors()
    normal = tuple(i for i in SLIM if i not in rare)
    pairs = {(i,j):p for i,j in combinations(SLIM,2) if (p := meet(LINES[i],LINES[j]))}
    values = {p:len(rich_through(p)) for p in pairs.values()}
    rich_edges = tuple(pair for pair,p in pairs.items() if values[p])
    assert all(i not in rare for pair in rich_edges for i in pair)
    groups = set()
    for first,second in combinations(rich_edges,2):
        union = set(first+second)
        if len(union)==4:
            groups.add(tuple(sorted(union)))
        else:
            groups.update(tuple(sorted((*union,x))) for x in normal if x not in union)
    for a,b in rich_edges:
        groups.update(tuple(sorted((a,b,c,d))) for c in normal if c not in (a,b) for d in rare)
    for a,b in combinations(rare,2):
        groups.update(tuple(sorted((a,b,c,d))) for c,d in combinations(SLIM,2) if not {a,b} & {c,d})
    for a,b,c,d in sorted(groups):
        for i,j,k,l in ((a,b,c,d),(a,c,b,d),(a,d,b,c)):
            outer = tuple(pairs.get(tuple(sorted((p,q)))) for p,q in ((i,k),(i,l),(j,k),(j,l)))
            if None in outer or len(set(outer))!=4:
                continue
            need = 6-sum(values[p] for p in outer)
            if need<=4+sum(i in rare for i in (a,b,c,d)):
                yield (a,b,c,d),outer,need


@cache
def axial_candidates(arms,need):
    options,_ = nonrich_anchors()
    possible = set().union(*(pair_axes(i,j) for i,j in combinations(arms,2)))
    if need<=2:
        possible.update(l for i in arms for l,n in options[i].items() if n>=2)
    return tuple(l for l in possible if sum(options[i].get(l,0) for i in arms)>=need)


def main():
    print('deletion orbits with at least six necessary rich incidences',minimum_rich_census(),flush=True)
    counts = Counter()
    unresolved = []
    for arms,outside,need in arm_cycles():
        counts['outside cycles'] += 1
        initial = ALL
        shift = tuple(sum(side(LINES[i],p) for p in outside) for i in arms)
        for i,d in zip(arms,shift):
            initial &= arm_margin(i,d,3)
            if not initial:
                break
        if not initial:
            continue
        counts['cycles with eligible deletions'] += 1
        for axis in axial_candidates(arms,need):
            if any(not side(axis,p) for p in outside):
                continue
            inside = inner_points(axis,arms)
            if inside is None:
                continue
            mask = initial
            for i,d in zip(arms,shift):
                mask &= arm_margin(i,d+sum(side(LINES[i],p) for p in inside),0)
                if not mask:
                    break
            if not mask:
                continue
            mask &= keep_high(*old_masks(axis),sum(side(axis,p) for p in outside))
            if not mask:
                continue
            counts['fixed placements passing all five support margins'] += 1
            for index in mask_indices(mask):
                counts['deletion placements after margins'] += 1
                old = tuple(p for j,p in enumerate(OLD) if not DELETIONS[index] & (1 << j))
                if min_balance(old+outside+inside)>=3:
                    unresolved.append((index,axis,arms,outside,inside))
    print(dict(counts))
    print('unresolved',len(unresolved),unresolved[:10])
    assert not unresolved


if __name__=='__main__':
    main()
