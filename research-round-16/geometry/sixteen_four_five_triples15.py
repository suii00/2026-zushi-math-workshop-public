"""A four-new axis and at least five selected three-new supports."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations

from audit_low_usefulness import LINES, OLD, OLD_SET, bits, cross, meet, min_balance, population, side
from seven_general15 import samples_on_line


DELETIONS = tuple(bits(dead) for dead in combinations(range(len(OLD)),5))


def outside_patterns():
    hits = defaultdict(set)
    for i,j in combinations(range(len(LINES)),2):
        if p := meet(LINES[i],LINES[j]):
            hits[p].update((i,j))
    centers = defaultdict(list)
    for p,axes in hits.items():
        for three in combinations(sorted(axes),3):
            for axis in three:
                centers[axis].append((p,tuple(i for i in three if i!=axis)))
    found = set()
    for common,records in centers.items():
        for (a,(u,v)),(b,pair) in combinations(records,2):
            if a==b or len({common,u,v,*pair})!=5:
                continue
            for x,y in (pair,pair[::-1]):
                c,d = meet(LINES[u],LINES[x]),meet(LINES[v],LINES[y])
                outside = (a,b,c,d)
                if None in outside or len(set(outside))!=4:
                    continue
                if any(not side(cross(p,q),r) for p,q,r in combinations(outside,3)):
                    continue
                diagonal = tuple(sorted(p for i,j in ((u,y),(v,x)) if (p := meet(LINES[i],LINES[j]))))
                if diagonal:
                    found.add((tuple(sorted(outside)),tuple(sorted((common,u,v,x,y))),diagonal))
    return found


def layouts(exteriors):
    found = set()
    for outside,arms,diagonal in exteriors:
        for axis in {cross(p,q) for p in diagonal for q in OLD}:
            if any(not side(axis,p) for p in outside):
                continue
            cuts = {meet(axis,LINES[i]) for i in arms}
            if None in cuts or not 3<=len(cuts)<=4:
                continue
            pieces = tuple(sorted((*outside,*cuts)))
            found.add((axis,arms,pieces,8-len(pieces)))
    return found


@cache
def old_masks(line):
    plus,minus,on = (bits(j for j,p in enumerate(OLD) if side(line,p)==i)
                     for i in (1,-1,0))
    return plus,minus,on


@cache
def old_line_rows(i):
    pos,neg,on = old_masks(LINES[i])
    rows = {}
    width = (len(DELETIONS)+7)//8
    for j,dead in enumerate(DELETIONS):
        left = ~dead
        s = population(on & left)
        if s>=2:
            key = s,population(pos & left)-population(neg & left)
            if key not in rows:
                rows[key] = bytearray(width)
            rows[key][j//8] |= 1 << (j%8)
    return {key:int.from_bytes(row,"little") for key,row in rows.items()}


@cache
def allowed(i,shift,moving):
    good = 0
    signs = (-1,1) if moving else (0,)
    for (s,score),mask in old_line_rows(i).items():
        if any(3<=abs(score+shift+x)<s+2 for x in signs):
            good |= mask
    return good


def high_axis_works(axis,points,kept):
    pos,neg,on = old_masks(axis)
    s = population(on & kept)
    if not s:
        return False
    value = population(pos & kept)-population(neg & kept)+sum(side(axis,p) for p in points)
    return 3<=abs(value)<s+3


def candidate_survives(old,points,axis,arms,moving):
    fixed = old+points
    if min_balance(fixed)+moving<=2:
        return False
    if not moving:
        return True
    return any(min_balance(fixed+(p,))>=3 for p in samples_on_line(axis,OLD+points)
               if p not in OLD_SET and p not in points
               and all(side(LINES[i],p) for i in arms))


def main():
    outsiders = outside_patterns()
    placements = layouts(outsiders)
    print("outside patterns",len(outsiders))
    print("four-axis layouts by number of movers",sorted(Counter(m for _,_,_,m in placements).items()),
          flush=True)
    passed,highway = Counter(),Counter()
    unresolved = []
    for axis,arms,points,moving in placements:
        eligible = (1 << len(DELETIONS))-1
        for i in arms:
            shift = sum(side(LINES[i],p) for p in points)
            eligible &= allowed(i,shift,moving)
            if not eligible:
                break
        while eligible:
            low = eligible & -eligible
            eligible ^= low
            index = low.bit_length()-1
            dead = DELETIONS[index]
            kept = ((1 << len(OLD))-1)^dead
            passed[moving] += 1
            if not high_axis_works(axis,points,kept):
                continue
            highway[moving] += 1
            old = tuple(p for j,p in enumerate(OLD) if kept & (1 << j))
            if candidate_survives(old,points,axis,arms,moving):
                unresolved.append((dead,axis,arms,points,moving))
    print("passing five supporting three-line margins",sorted(passed.items()))
    print("also passing the four-axis margin",sorted(highway.items()))
    print("unresolved",len(unresolved),unresolved[:10])
    assert not unresolved


if __name__=="__main__":
    main()
