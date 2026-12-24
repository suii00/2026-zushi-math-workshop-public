"""A useful four-new axis through one original point and two or three useful triples."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product

from audit_low_usefulness import LINES, OLD, ON, RICH, bits, cross, meet, population, side
from seven_general15 import DELETIONS, pivot_profile, placements, possible
from seven_single_four_high import balanced_line, passes, pencil

OLD_LINES = frozenset(LINES)


@lru_cache(maxsize=32768)
def finite_axes(pivot, supports, triple):
    crossings = {p for l,m in combinations(supports,2)
                 if (p:=meet(LINES[l],LINES[m])) is not None}
    axes = {cross(pivot,p) for p in crossings} - OLD_LINES
    result = []
    for axis in axes:
        high = tuple(LINES[i] for i in triple)+(axis,)
        required = tuple(meet(l,m) for l,m in combinations(high,2))
        if None not in required and len(set(required)) == len(required):
            result.append((axis,tuple(sorted(required))))
    return result


@lru_cache(maxsize=131072)
def rich_at(point):
    return frozenset(i for i in RICH if not side(LINES[i],point))


@lru_cache(maxsize=131072)
def triangle_sides(triple):
    outsiders = tuple(meet(LINES[i],LINES[j]) for i,j in combinations(triple,2))
    if None in outsiders or len(set(outsiders)) != 3:
        return (), ()
    use = tuple(sorted(set().union(*(rich_at(p) for p in outsiders))-set(triple)))
    return outsiders,use


def three_triples(rich_count,hard_min):
    covers, found, unresolved = Counter(), Counter(), Counter()
    by_pair = defaultdict(list)
    for triple in combinations(range(len(LINES)),3):
        if sum(i in RICH for i in triple) != rich_count:
            continue
        outside,use = triangle_sides(triple)
        for q in (2,3):
            for chosen in combinations(use,q):
                by_pair[chosen].append((triple,outside))
    print("pair-support keys with geometric triple options",len(by_pair),flush=True)
    for dead in DELETIONS:
        hard,pair,active = pivot_profile(dead)
        size = population(hard)
        if not hard_min <= size <= 13:
            continue
        old = tuple(p for i,p in enumerate(OLD) if i not in dead)
        scores = {}
        for i,delta in active:
            order = [j for j in ON[i] if j not in dead]
            mask = hard & bits(order[r] for r in possible(len(order),delta,3))
            if mask:
                scores[i] = mask
        for q in range(max(2,(size-6)//2),4):
            for chosen in combinations(pair,q):
                residual = hard
                for i in chosen:
                    residual &= ~pair[i]
                for triple,outside in by_pair.get(chosen,()):
                    if any(i not in scores for i in triple):
                        continue
                    left = residual & ~(scores[triple[0]]|scores[triple[1]]|scores[triple[2]])
                    if population(left)>1:
                        continue
                    supports = chosen+triple
                    possible_pivots = left or hard
                    for i,pivot in enumerate(OLD):
                        if not possible_pivots & (1 << i):
                            continue
                        covers[size,q] += 1
                        for axis,anchors in finite_axes(pivot,supports,triple):
                            if any(not side(axis,p) for p in outside):
                                continue
                            hits = {meet(axis,LINES[j]) for j in supports}
                            if None in hits or not 3 <= len(hits) <= 4:
                                continue
                            fixed = tuple(sorted(hits | set(outside)))
                            moving = ((axis,False),)*(7-len(fixed))
                            found[len(moving)] += 1
                            if passes(old,pivot,axis,fixed,moving):
                                unresolved[len(moving)] += 1
                                print("unresolved",dead,pivot,axis,supports,fixed,moving,flush=True)
    print("three useful triples, number rich",rich_count)
    print("support-pivot choices",sorted(covers.items()))
    print("templates",sorted(found.items()))
    print("unresolved",sorted(unresolved.items()))


@lru_cache(maxsize=16384)
def endpoints_of_possible_supports(triple):
    a,b = (LINES[i] for i in triple)
    join = meet(a,b)
    if join is None:
        return None, {}
    endpoints = {}
    for i in RICH:
        if i in triple:
            continue
        if not side(LINES[i],join):
            endpoints[i] = ((None,None,False),)
            continue
        p,q = meet(a,LINES[i]),meet(b,LINES[i])
        options = []
        if p is not None:
            options.append((p,None,False))
        if q is not None:
            options.append((None,q,False))
        if p is not None and q is not None and p!=q:
            options.append((p,q,True))
        if options:
            endpoints[i] = tuple(options)
    return join,endpoints


@lru_cache(maxsize=65536)
def assignments(triple,chosen):
    join,endpoints = endpoints_of_possible_supports(triple)
    out = set()
    for selection in product(*(endpoints[i] for i in chosen)):
        left = {p for p,_,_ in selection if p is not None}
        right = {q for _,q,_ in selection if q is not None}
        if max(len(left),len(right))>1 or left&right:
            continue
        off = [i for i,(_,_,r) in zip(chosen,selection) if r]
        if len(off)>1:
            continue
        fixed = tuple(sorted(left|right|{join}))
        moves = tuple(LINES[i] for points,i in zip((left,right),triple) if not points)
        if len(moves)>1:
            continue
        contacts = tuple(i for i in chosen if i not in off)+triple
        out.add((fixed,moves,contacts))
    return tuple(sorted(out))


@lru_cache(maxsize=65536)
def known_axes(pivot,contacts,others):
    crossings = {p for l,m in combinations(contacts,2)
                 if (p:=meet(LINES[l],LINES[m])) is not None and p not in others}
    result = []
    for axis in {cross(pivot,p) for p in crossings} - OLD_LINES:
        if any(not side(axis,p) for p in others):
            continue
        hits = {meet(axis,LINES[i]) for i in contacts}
        if None not in hits and 2 <= len(hits) <= 4:
            result.append((axis,tuple(sorted(hits))))
    return result


def two_triple_index(rich_count):
    indexed = defaultdict(set)
    for triple in combinations(range(len(LINES)),2):
        if sum(i in RICH for i in triple) != rich_count:
            continue
        join,proposals = endpoints_of_possible_supports(triple)
        if len(proposals)<3:
            continue
        left = {p for options in proposals.values() for p,_,_ in options if p is not None}
        right = {p for options in proposals.values() for _,p,_ in options if p is not None}
        for a,b in product(sorted(left)+[None],sorted(right)+[None]):
            fixed = tuple(sorted(p for p in (join,a,b) if p is not None))
            if len(fixed)<2:
                continue
            available = set().union(*(rich_at(p) for p in fixed))-set(triple)
            if len(available)<3:
                continue
            moving = tuple(LINES[i] for i,p in zip(triple,(a,b)) if p is None)
            for q in range(3,min(5-rich_count,len(available))+1):
                for chosen in combinations(sorted(available),q):
                    if any(p is not None and not any(i in rich_at(p) for i in chosen) for p in (a,b)):
                        continue
                    contacts = tuple(i for i in chosen if sum(i in rich_at(p) for p in fixed)==1)+triple
                    indexed[chosen].add((triple,fixed,moving,contacts))
    return indexed


def two_triples_indexed(rich_count,hard_min):
    indexed = two_triple_index(rich_count)
    print("pair keys / supported outsider layouts",
          len(indexed),sum(map(len,indexed.values())),flush=True)
    covers, shapes, unresolved = Counter(), Counter(), Counter()
    for dead in DELETIONS:
        hard,pair,active = pivot_profile(dead)
        size = population(hard)
        if not hard_min <= size <= 2*(7-rich_count)+1:
            continue
        old = tuple(p for i,p in enumerate(OLD) if i not in dead)
        scores = {}
        for i,delta in active:
            order = [j for j in ON[i] if j not in dead]
            mask = hard & bits(order[r] for r in possible(len(order),delta,3))
            if mask:
                scores[i] = mask
        for q in range((size-4)//2,6-rich_count):
            for chosen in combinations(pair,q):
                if chosen not in indexed:
                    continue
                residual = hard
                for i in chosen:
                    residual &= ~pair[i]
                if population(residual)>5:
                    continue
                for triple,outside,other_moves,contacts in indexed[chosen]:
                    if any(i not in scores for i in triple):
                        continue
                    left = residual & ~(scores[triple[0]]|scores[triple[1]])
                    if population(left)>1:
                        continue
                    pivots = left or hard
                    for i,pivot in enumerate(OLD):
                        if not pivots & (1 << i) or any(not side(LINES[k],pivot) for k in contacts):
                            continue
                        covers[q] += 1
                        for axis,hits in known_axes(pivot,contacts,outside):
                            fixed = tuple(sorted(hits+outside))
                            moving = ((axis,False),)*(4-len(hits))
                            moving += tuple((line,True) for line in other_moves)
                            shapes[q,len(moving)] += 1
                            if passes(old,pivot,axis,fixed,moving):
                                unresolved[q,len(moving)] += 1
                                print("finite survivor",dead,pivot,axis,chosen,triple,fixed,moving,flush=True)
                        if len(contacts)==4:
                            assert not other_moves
                            shapes[q,"pencil"] += 1
                            if pencil(old,pivot,contacts,outside,()):
                                unresolved[q,"pencil"] += 1
                                print("pencil survivor",dead,pivot,contacts,outside,flush=True)
    print("two useful triples, number rich",rich_count)
    print("support-pivot choices",sorted(covers.items()))
    print("templates",sorted(shapes.items(),key=str))
    print("unresolved",sorted(unresolved.items(),key=str))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--triples",type=int,choices=(2,3),required=True)
    parser.add_argument("--rich-count",type=int,choices=(0,1),required=True)
    parser.add_argument("--hard-min",type=int,default=11,choices=(11,13,15))
    parser.add_argument("--direct",action="store_true",
                        help="use the alternate per-deletion enumeration for two triples")
    args = parser.parse_args()
    t = args.triples
    if t == 3:
        three_triples(args.rich_count,args.hard_min)
        return
    if not args.direct:
        two_triples_indexed(args.rich_count,args.hard_min)
        return
    max_pairs = 3 if t==3 else 5-args.rich_count
    covers, shapes, unresolved = (Counter() for _ in range(3))
    processed = 0
    for dead in DELETIONS:
        hard,pair,active = pivot_profile(dead)
        size = population(hard)
        if size < args.hard_min or size > 2*(t+max_pairs)+1:
            continue
        scores = {}
        old = tuple(p for i,p in enumerate(OLD) if i not in dead)
        for i,delta in active:
            order = [j for j in ON[i] if j not in dead]
            mask = hard & bits(order[r] for r in possible(len(order),delta,3))
            if mask:
                scores[i] = mask
        highs = []
        for triple in combinations(scores,t):
            if sum(i in RICH for i in triple) != args.rich_count:
                continue
            meetings = tuple(meet(LINES[i],LINES[j]) for i,j in combinations(triple,2))
            if None in meetings or len(set(meetings)) != len(meetings):
                continue
            combined = 0
            for i in triple:
                combined |= scores[i]
            _, end = endpoints_of_possible_supports(triple)
            eligible = tuple(i for i in pair if i in end)
            if len(eligible) >= (size-4)//2:
                highs.append((triple,combined,eligible))
        for triple,covered,eligible in highs:
            for q in range((size-4)//2,min(max_pairs,len(eligible))+1):
                for chosen in combinations(eligible,q):
                    remains = hard & ~covered
                    for i in chosen:
                        remains &= ~pair[i]
                    if population(remains)>1:
                        continue
                    pivots = remains or hard
                    possibilities = assignments(triple,chosen)
                    if not possibilities:
                        continue
                    for i,pivot in enumerate(OLD):
                        if not pivots & (1 << i):
                            continue
                        covers[q] += 1
                        for outsiders,other_movers,contacts in possibilities:
                            if any(not side(LINES[k],pivot) for k in contacts):
                                continue
                            for axis,hits in known_axes(pivot,contacts,outsiders):
                                fixed = tuple(sorted(hits+outsiders))
                                moving = ((axis,False),)*(4-len(hits))
                                moving += tuple((l,True) for l in other_movers)
                                assert len(fixed)+len(moving) == 7
                                shapes[q,len(moving)] += 1
                                if passes(old,pivot,axis,fixed,moving):
                                    unresolved[q,len(moving)] += 1
                                    print("finite survivor",dead,pivot,axis,chosen,triple,fixed,moving,flush=True)
                            if len(contacts)==4:
                                assert not other_movers
                                shapes[q,"pencil"] += 1
                                if pencil(old,pivot,contacts,outsiders,()):
                                    unresolved[q,"pencil"] += 1
                                    print("pencil survivor",dead,pivot,contacts,outsiders,flush=True)
        processed += 1
        if processed % 250 == 0:
            print("deletions processed",processed,flush=True)
    print("triple count and rich count",t,args.rich_count)
    print("support-pivot choices",sorted(covers.items()))
    print("templates",sorted(shapes.items(),key=str))
    print("unresolved",sorted(unresolved.items(),key=str))


if __name__ == "__main__":
    main()
