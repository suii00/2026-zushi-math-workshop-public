"""Three new triple lines that can all serve hard pivots: exact triangle enumeration."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from fractions import Fraction
from four_triples import (OLD, LINES, RICH, cross, crossing, rich_at, dot, sign,
                          deletion_masks, test_old)


@lru_cache(None)
def old_at(p):
    return tuple(i for i, line in enumerate(LINES) if dot(line, p) == 0)


def meet(i,j):
    return None if i==j else crossing(*sorted((i,j)))


def candidates():
    fixed, moving = set(), set()
    def record(sides, vertices, extras):
        indices = [i for i in range(3) if extras[i] is None]
        pts = vertices + tuple(p for p in extras if p is not None)
        if len(set(pts)) != len(pts):
            return
        if indices:
            moving.add((tuple(sorted(pts)), sides[indices[0]]))
        else:
            mult = Counter(cross(u,v) for u,v in combinations(pts,2))
            if sorted(mult.values()) == [1]*6+[3]*3:
                fixed.add(tuple(sorted(pts)))

    # At least one rich diagonal. Select any three rich pair lines.
    for sides in combinations(range(len(LINES)),3):
        a,b,c = sides
        vertices = (meet(b,c),meet(a,c),meet(a,b))
        if None in vertices or len(set(vertices)) < 3:
            continue
        diagonal = []
        for side,v in zip(sides,vertices):
            diagonal.append(tuple(p for l in rich_at(v) if l not in sides
                                  if (p:=meet(l,side)) is not None and p not in vertices))
        if not any(diagonal):
            continue
        # Three diagonals, or two and one rich edge between added side points.
        for extras in product(*diagonal):
            record(sides,vertices,extras)
        for i,j in combinations(range(3),2):
            k = 3-i-j
            for u,v in product(diagonal[i],diagonal[j]):
                if u==v: continue
                point = [None]*3
                point[i],point[j] = u,v
                if (set(rich_at(u)) & set(rich_at(v))) - set(sides):
                    record(sides,vertices,point)
                for p in (u,v):
                    for l in rich_at(p):
                        if l not in sides and (q:=meet(l,sides[k])) is not None:
                            point[k] = q
                            record(sides,vertices,point)
        # One diagonal and two rich edges between added side points form a tree.
        for i in range(3):
            for u in diagonal[i]:
                for j,k in permutations(set(range(3))-{i},2):
                    for l in rich_at(u):
                        if l in sides or (v:=meet(l,sides[j])) is None or u==v:
                            continue
                        for anchor in (u,v):
                            for m in rich_at(anchor):
                                if m in sides or m==l or (w:=meet(m,sides[k])) is None:
                                    continue
                                point = [None]*3
                                point[i],point[j],point[k] = u,v,w
                                record(sides,vertices,point)

    # Three rich edges among the added side points form a noncollinear triangle.
    for rich_sides in combinations(RICH,3):
        l,m,n = rich_sides
        u,v,w = extras = (meet(m,n),meet(l,n),meet(l,m))
        if None in extras or len(set(extras)) != 3: continue
        options = [set(old_at(p))-set(rich_sides) for p in extras]
        for sides in product(*options):
            if len(set(sides))!=3: continue
            a,b,c=sides
            vertices=(meet(b,c),meet(a,c),meet(a,b))
            if None not in vertices:
                record(sides,vertices,extras)
    return fixed,moving


def interval_samples(line, landmarks):
    a,b,c = line
    x0,y0 = (Fraction(-c,a), Fraction(0)) if a else (Fraction(0),Fraction(-c,b))
    cuts=set()
    for u,v,w in {cross(p,q) for p,q in combinations(landmarks,2)}:
        slope = u*b-v*a
        if slope:
            cuts.add(-(u*x0+v*y0+w)/slope)
    cuts=sorted(cuts)
    assert cuts
    samples = cuts+[cuts[0]-1,cuts[-1]+1]+[(x+y)/2 for x,y in zip(cuts,cuts[1:])]
    from four_triples import homogeneous
    return {homogeneous(x0+b*t,y0-a*t,1) for t in samples}


def main():
    masks,_=deletion_masks()
    fixed,moving=candidates()
    print("six fixed points",len(fixed),"five fixed and one on an old line",len(moving),flush=True)
    survivors=[(pts,allowed) for pts in fixed if (allowed:=test_old(pts,masks))]
    moving_old=0
    for pts,side in moving:
        # All old-line signs stay constant between cuts. The other five fixed
        # new points are included so all determined-line signs also stay constant.
        for p in interval_samples(LINES[side], OLD+pts):
            if p in OLD or p in pts: continue
            full = pts+(p,)
            if (allowed:=test_old(full,masks)):
                survivors.append((full,allowed))
                moving_old+=1
    print("fixed configurations passing old lines",len(survivors)-moving_old,
          "one-variable representatives passing old lines",moving_old)
    deletions=list(combinations(range(21),3))
    count=0
    for pts,mask in survivors:
        for i,dead in enumerate(deletions):
            if mask & (1<<i):
                full=tuple(p for j,p in enumerate(OLD) if j not in dead)+pts
                lines={cross(p,q) for p,q in combinations(full,2)}
                witness=min(lines, key=lambda l: (abs(sum(sign(dot(l,p)) for p in full)), l))
                sides=Counter(sign(dot(witness,p)) for p in full)
                assert abs(sides[1]-sides[-1])<=2 and sides[0]>=2
                print("deleted indices",dead,"new points",pts,"witness",witness,
                      "left/on/right",(sides[-1],sides[0],sides[1]))
                count+=1
    print("surviving deletion/representative pairs checked on all determined lines",count)
    print("cases with all determined-line imbalances at least three",0)


if __name__=="__main__":
    main()
