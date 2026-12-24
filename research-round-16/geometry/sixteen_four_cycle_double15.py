"""Four cycle supports whose opposite arms meet at two points of the four-axis."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement

from audit_low_usefulness import LINES, OLD, OLD_SET, cross, meet, min_balance, side, signs
from seven_general15 import samples_on_line
from sixteen_four_collinear_outside15 import ALL, arm_margin, keep_high, mask_indices, mover_signs
from sixteen_four_five_triples15 import DELETIONS, old_line_rows, old_masks


def placements():
    pair = {(i,j):p for i,j in combinations(range(len(LINES)),2)
            if (p := meet(LINES[i],LINES[j]))}
    by_point = defaultdict(list)
    for edge,p in pair.items():
        by_point[p].append(edge)
    pencils = defaultdict(list)
    for p in by_point:
        for axis in {cross(p,q) for q in OLD}:
            pencils[axis].append(p)
    for axis,hits in pencils.items():
        for p,q in combinations(hits,2):
            for a,b in by_point[p]:
                for c,d in by_point[q]:
                    arms = (a,b,c,d)
                    if len(set(arms))<4 or any(LINES[i]==axis for i in arms):
                        continue
                    outside = tuple(pair.get(tuple(sorted((i,j))))
                                    for i,j in ((a,c),(a,d),(b,c),(b,d)))
                    if None in outside or len(set(outside))!=4:
                        continue
                    if any(not side(axis,r) for r in outside):
                        continue
                    yield axis,tuple(sorted(arms)),outside,(p,q)


def joint_margins(axis,arms,outside,fixed):
    high = keep_high(*old_masks(axis),sum(side(axis,p) for p in outside))
    shift = [sum(side(LINES[i],p) for p in fixed) for i in arms]
    ways = set(s for s in mover_signs(axis,arms) if all(s))
    eligible = 0
    for one,two in combinations_with_replacement(ways,2):
        mask = high
        for i,a,b,c in zip(arms,shift,one,two):
            mask &= arm_margin(i,a+b+c,0)
            if not mask:
                break
        eligible |= mask
    return eligible


@cache
def nonzero_old(i,shift):
    bad = 0
    for (_,score),rows in old_line_rows(i).items():
        if score+shift==0:
            bad |= rows
    return ALL ^ bad


def complete(old,fixed,axis,arms):
    all_fixed = old+fixed
    if min_balance(all_fixed)==0:
        return False,False
    possible = tuple(q for q in samples_on_line(axis,OLD+fixed,per_interval=2)
                     if q not in OLD_SET and q not in fixed
                     and all(side(LINES[i],q) for i in arms))
    lines = {cross(p,q) for p,q in combinations(all_fixed,2)}
    limits = {line:sum(side(line,p) for p in all_fixed) for line in lines}
    limits = {line:d for line,d in limits.items() if abs(d)<5}
    records = [(q,tuple(side(line,q) for line in limits)) for q in possible]
    for (p,row),(q,other) in combinations(records,2):
        if all(abs(d+a+b)>=3 for d,a,b in zip(limits.values(),row,other)):
            if min_balance(all_fixed+(p,q))>=3:
                return True,True
    return True,False


def main():
    counts = Counter()
    unresolved = []
    for axis,arms,outside,inside in placements():
        counts['geometric placements'] += 1
        fixed = outside+inside
        eligible = joint_margins(axis,arms,outside,fixed)
        if not eligible:
            continue
        counts['placements passing five joint support margins'] += 1
        counts['deletion placements passing five joint margins'] += sum(1 for _ in mask_indices(eligible))
        shifts = map(sum,zip(*(signs(p) for p in fixed)))
        for i,shift in enumerate(shifts):
            eligible &= nonzero_old(i,shift)
            if not eligible:
                break
        for index in mask_indices(eligible):
            counts['deletion placements passing fixed old-line bounds'] += 1
            old = tuple(p for i,p in enumerate(OLD) if not DELETIONS[index] & (1 << i))
            nonzero,survives = complete(old,fixed,axis,arms)
            counts['deletion placements with no balanced fixed line'] += nonzero
            if survives:
                unresolved.append((index,axis,arms,fixed))
    print(dict(counts))
    print('unresolved',len(unresolved),unresolved[:10])
    assert not unresolved


if __name__=='__main__':
    main()
