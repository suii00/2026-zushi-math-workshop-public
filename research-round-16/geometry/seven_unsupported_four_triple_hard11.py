"""One unsupported 4-new axis, one useful triple, and four useful pair lines."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product

from audit_low_usefulness import LINES, OLD, ON, bits, cross, meet, population, side
from seven_general15 import DELETIONS, pivot_profile, possible
from seven_single_four_high import bundles, passes, pencil

OLD_LINES = frozenset(LINES)


@cache
def outsiders(trans, edges, high, shared):
    result = set()
    for n in range(1,4):
        for blocks in bundles(trans,n):
            slots = blocks+((),)*(3-n)
            k_choices = tuple(combinations(range(3),2)) if shared else ((0,1,2),)
            for spine, edge_ends in product(k_choices,
                                            product(tuple(combinations(range(3),2)),repeat=len(edges))):
                if len(set(edge_ends)) != len(edge_ends):
                    continue
                fixed, moving = [], []
                for j,block in enumerate(slots):
                    group = block+tuple(i for i,ends in zip(edges,edge_ends) if j in ends)
                    if j in spine:
                        group += (high,)
                    if not group:
                        break
                    if len(group)==1:
                        moving.append(LINES[group[0]])
                        continue
                    anchor = meet(LINES[group[0]],LINES[group[1]])
                    if anchor is None or any(side(LINES[i],anchor) for i in group[2:]):
                        break
                    fixed.append(anchor)
                else:
                    if len(set(fixed)) == len(fixed) and len(moving)<=1:
                        result.add((tuple(sorted(fixed)),tuple(sorted(moving))))
    return result


def main():
    contexts = defaultdict(list)
    for dead in DELETIONS:
        hard,pair,active = pivot_profile(dead)
        if population(hard) != 11:
            continue
        old = tuple(p for i,p in enumerate(OLD) if i not in dead)
        triple = {}
        for i,delta in active:
            order = [j for j in ON[i] if j not in dead]
            covered = hard & bits(order[k] for k in possible(len(order),delta,3))
            if population(covered)==2:
                triple[i] = covered
        for chosen in combinations((i for i,mask in pair.items() if population(mask)==2),4):
            uncovered = hard
            for i in chosen:
                uncovered &= ~pair[i]
            if population(uncovered) != 3:
                continue
            for high,mask in triple.items():
                if high not in chosen and not mask & ~uncovered:
                    pivot = OLD[(uncovered & ~mask).bit_length()-1]
                    contexts[pivot,chosen,high].append((dead,old))
    print("pivot/support groups",len(contexts),flush=True)
    tested, survives = Counter(), Counter()
    for (pivot,chosen,high),cases in contexts.items():
        for shared in (False,True):
            for n in (range(3) if shared else (0,)):
                for edges in combinations(chosen,n):
                    trans = tuple(i for i in chosen if i not in edges)
                    contacts = trans+((high,) if shared else ())
                    if any(not side(LINES[i],pivot) for i in contacts):
                        continue
                    ext = outsiders(trans,edges,high,shared)
                    axes = {cross(pivot,p) for i,j in combinations(contacts,2)
                            if (p:=meet(LINES[i],LINES[j])) is not None} - OLD_LINES
                    for axis in axes:
                        hits = {meet(axis,LINES[i]) for i in contacts}
                        if None in hits:
                            continue
                        for fixed_out,moving_out in ext:
                            if any(not side(axis,p) for p in fixed_out):
                                continue
                            fixed = tuple(sorted(hits|set(fixed_out)))
                            moving = ((axis,False),)*(4-len(hits))
                            moving += tuple((line,True) for line in moving_out)
                            assert len(fixed)+len(moving)==7
                            for dead,old in cases:
                                tested[shared,"finite",len(moving)] += 1
                                if passes(old,pivot,axis,fixed,moving):
                                    survives[shared,"finite"] += 1
                                    print("finite survivor",dead,pivot,contacts,axis,fixed,moving,flush=True)
                    if len(contacts)>4:
                        continue
                    for fixed_out,moving_out in ext:
                        for dead,old in cases:
                            tested[shared,"pencil",len(moving_out)] += 1
                            if pencil(old,pivot,contacts,fixed_out,moving_out):
                                survives[shared,"pencil"] += 1
                                print("pencil survivor",dead,pivot,contacts,fixed_out,moving_out,flush=True)
    print("tested by shared status and geometry",sorted(tested.items()))
    print("unresolved",sorted(survives.items()))


if __name__ == "__main__":
    main()
