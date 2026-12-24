"""Four selected triple supports, with three of the four outsiders collinear."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations

from audit_low_usefulness import BASE, LINES, OLD, OLD_SET, cross, meet, min_balance, population, side
from audit_sharpness15 import affine, integer_vector
from seven_general15 import samples_on_line
from sixteen_four_five_triples15 import DELETIONS, old_line_rows, old_masks


ALL = (1 << len(DELETIONS))-1
OLD_LINE_ORDER = tuple(sorted(range(len(LINES)),key=lambda i:abs(BASE[i])))


@cache
def arm_margin(i,shift,remaining):
    possible = 0
    for (s,d),rows in old_line_rows(i).items():
        if any(3<=abs(d+shift+2*j-remaining)<s+2 for j in range(remaining+1)):
            possible |= rows
    return possible


def outside_patterns():
    exterior = defaultdict(set)
    for i,j in combinations(range(len(LINES)),2):
        if p := meet(LINES[i],LINES[j]):
            exterior[p].update((i,j))
    for p,above in exterior.items():
        for arms in combinations(sorted(above),3):
            for i,line in enumerate(LINES):
                if not side(line,p):
                    continue
                on_line = tuple(meet(line,LINES[j]) for j in arms)
                if None in on_line:
                    continue
                outside = (p,*on_line)
                possible = arm_margin(i,side(line,p),4)
                for j in arms:
                    possible &= arm_margin(j,sum(side(LINES[j],q) for q in outside),3)
                if possible:
                    yield outside,arms,i,possible


def slope(p,q):
    x,y,z = p
    u,v,w = q
    if dx := u*z-x*w:
        return Fraction(v*z-y*w,dx)


def parallel(line):
    a,b,_ = line
    return Fraction(-a,b) if b else None


def axis_at(p,t):
    x,y = affine(p)
    if t is None:
        return integer_vector((Fraction(1),Fraction(0),-x))
    return integer_vector((-t,Fraction(1),t*x-y))


def intervals(cuts,lo=None,hi=None):
    points = tuple(sorted(t for t in set(cuts) if t is not None
                          and (lo is None or t>lo) and (hi is None or t<hi)))
    edges = (lo,*points,hi)
    yield from ((p,p,p) for p in points)
    for a,b in zip(edges,edges[1:]):
        if a is None and b is None:
            value = Fraction(0)
        elif a is None:
            value = b-1
        elif b is None:
            value = a+1
        else:
            value = (a+b)/2
        yield a,b,value


def refine(cell,cuts):
    lo,hi,value = cell
    if lo==hi:
        yield cell
    else:
        yield from intervals(cuts,lo,hi)


def mover_signs(axis,selected):
    a,b,c = axis
    coord = 0 if b else 1
    cuts = [affine(p)[coord] for i in selected if (p := cross(axis,LINES[i])) and p[2]]
    for _,_,t in intervals(cuts):
        q = integer_vector((t,(-a*t-c)/b,Fraction(1)) if b else (Fraction(-c,a),t,Fraction(1)))
        yield tuple(side(LINES[i],q) for i in selected)


@cache
def high_old_rows(pos,neg,on):
    width = (len(DELETIONS)+7)//8
    out = {}
    for index,dead in enumerate(DELETIONS):
        kept = ~dead
        s = population(on & kept)
        if s:
            key = s,population(pos & kept)-population(neg & kept)
            if key not in out:
                out[key] = bytearray(width)
            out[key][index//8] |= 1 << (index%8)
    return {key:int.from_bytes(mask,"little") for key,mask in out.items()}


@cache
def keep_high(pos,neg,on,shift):
    mask = 0
    for (s,d),rows in high_old_rows(pos,neg,on).items():
        if 3<=abs(d+shift)<s+3:
            mask |= rows
    return mask


def inside(axis,outside,arms):
    if any(not side(axis,p) for p in outside):
        return None
    points = tuple(meet(axis,LINES[i]) for i in arms)
    return points if None not in points and len(set(points))==3 else None


def margin_cells(p,outside,arms,other,mask):
    selected = (*arms,other)
    boundaries = [slope(p,q) for q in (*OLD,*outside)]
    boundaries.extend(parallel(LINES[i]) for i in selected)
    for cell in (*intervals(boundaries),(None,None,None)):
        axis = axis_at(p,cell[2])
        inner = inside(axis,outside,arms)
        if inner is None:
            continue
        fixed = (*outside,*inner)
        shifts = tuple(sum(side(LINES[i],q) for q in fixed) for i in selected)
        enlarged = mask
        for i,s in zip(selected,shifts):
            enlarged &= arm_margin(i,s,1)
            if not enlarged:
                break
        if not enlarged:
            continue
        enlarged &= keep_high(*old_masks(axis),sum(side(axis,q) for q in outside))
        if not enlarged:
            continue
        eligible = 0
        for signs in mover_signs(axis,selected):
            possible = enlarged
            for i,s,t in zip(selected,shifts,signs):
                possible &= arm_margin(i,s+t,0)
            eligible |= possible
        if eligible:
            yield cell,eligible


@cache
def old_bounds(i,shift):
    impossible = 0
    for (_,d),rows in old_line_rows(i).items():
        if abs(d+shift)<=1:
            impossible |= rows
    return ALL ^ impossible


def mask_indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


@cache
def fixed_cuts(p,outside,arms):
    fixed_lines = {cross(q,r) for q,r in combinations((*OLD,*outside),2)}
    return frozenset(slope(p,q) for i in arms for line in fixed_lines
                     if (q := cross(LINES[i],line)) and q[2])


def first_refinement(p,cell,outside,arms):
    yield from refine(cell,fixed_cuts(p,outside,arms) if cell[0]!=cell[1] else ())


def full_refinement(p,cell,old,outside,arms):
    base = old+outside
    fixed_lines = {cross(q,r) for q,r in combinations(base,2)} | {LINES[i] for i in arms}
    boundaries = [parallel(l) for l in fixed_lines]
    boundaries.extend(slope(p,q) for l,m in combinations(fixed_lines,2)
                      if (q := cross(l,m)) and q[2])
    yield from refine(cell,boundaries if cell[0]!=cell[1] else ())


def can_complete(p,cell,old,outside,arms,other):
    for _,_,value in full_refinement(p,cell,old,outside,arms):
        axis = axis_at(p,value)
        inner = inside(axis,outside,arms)
        if inner is None:
            continue
        fixed = old+outside+inner
        for q in samples_on_line(axis,OLD+outside+inner):
            if q in OLD_SET or q in fixed or not side(LINES[other],q):
                continue
            if min_balance(fixed+(q,))>=3:
                return True
    return False


def fixed_witness(old,new):
    fixed = old+new
    lines = {cross(p,q) for p in old for q in new}
    lines.update(cross(p,q) for p,q in combinations(new,2))
    return any(abs(sum(side(l,p) for p in fixed))<=1 for l in lines)


def main():
    counts = Counter()
    unresolved = []
    for outside,arms,other,mask in outside_patterns():
        counts["outward patterns with loose margins"] += 1
        for p in OLD:
            if any(not side(LINES[i],p) for i in arms):
                continue
            for cell,eligible in margin_cells(p,outside,arms,other,mask):
                counts["pencil cells with four joint margins"] += 1
                for refined in first_refinement(p,cell,outside,arms):
                    axis = axis_at(p,refined[2])
                    inner = inside(axis,outside,arms)
                    if inner is None:
                        continue
                    new = outside+inner
                    possible = eligible
                    for j in OLD_LINE_ORDER:
                        possible &= old_bounds(j,sum(side(LINES[j],q) for q in new))
                        if not possible:
                            break
                    if not possible:
                        continue
                    counts["refined cells passing all old-line margins"] += 1
                    for index in mask_indices(possible):
                        old = tuple(q for i,q in enumerate(OLD) if not DELETIONS[index] & (1 << i))
                        if fixed_witness(old,new):
                            continue
                        counts["refined deletion cells passing all fixed-line bounds"] += 1
                        if can_complete(p,refined,old,outside,arms,other):
                            unresolved.append((outside,arms,other,p,refined,index))
        if counts["outward patterns with loose margins"]%250==0:
            print(dict(counts),flush=True)
    print(dict(counts))
    print("unresolved",len(unresolved),unresolved[:10])
    assert not unresolved


if __name__ == "__main__":
    main()
