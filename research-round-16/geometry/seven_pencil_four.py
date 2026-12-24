"""Five triple lines in two pencils: four of the triple lines old-supported."""
from collections import Counter
from itertools import combinations, permutations, product
from audit_low_usefulness import LINES, OLD_SET, cross, meet, min_balance, side
from seven_five_triples import old_masks, remaining
from seven_grid_four import pencil_may_pass
from seven_six_triples import INDEX, RICHSET, through
from seven_two_four_hard11 import check_fixed_axis_pair


def candidates():
    completed,one,two=set(),set(),set()
    centers={p for a,b in combinations(LINES,2) if (p:=meet(a,b)) and len(through(p))>=3}
    rich_cross={p for a,b in combinations(RICHSET,2) if (p:=meet(a,b))}
    def put(known,c):
        if c and c not in known and c not in OLD_SET:
            completed.add(tuple(sorted(known+(c,))))

    def complete_sides(a,b,s0,s1,t0,t1,rc=None):
        if not a or not b or a==b or len({s0,s1,t0,t1})!=4: return
        ab=cross(a,b)
        if ab in (s0,s1,t0,t1):return
        grid=tuple(meet(s,t) for s,t in product((s0,s1),(t0,t1)))
        if None in grid or len(set(grid+(a,b)))!=6: return
        known=grid+(a,b)
        if rc:
            if not side(ab,rc): put(known,rc)
            return
        # At least one rich opposite-corner line is already prescribed.
        r0,r1=cross(grid[0],grid[3]),cross(grid[1],grid[2])
        if not (r0 in RICHSET or r1 in RICHSET): return
        if r0 in RICHSET and r1 in RICHSET:
            one.add((ab,tuple(sorted(known))))
        for p in grid:
            for h in RICHSET & set(through(p)) - {s0,s1,t0,t1,r0,r1,ab}:
                put(known,meet(ab,h))

    # Both pencils have their two side lines old-supported; the axis AB may
    # be arbitrary. Either an opposite corner pair is rich, or two spokes are.
    for h in RICHSET:
        for u,v in combinations([p for p in centers if not side(h,p)],2):
            for (s0,t0),(s1,t1) in product(permutations(set(through(u))-{h},2),
                                             permutations(set(through(v))-{h},2)):
                complete_sides(meet(s0,s1),meet(t0,t1),s0,s1,t0,t1)
    for c in rich_cross:
        for h,g in combinations(RICHSET & set(through(c)),2):
            for u,v in product([p for p in centers if p!=c and not side(h,p)],
                               [p for p in centers if p!=c and not side(g,p)]):
                if u==v: continue
                su=set(through(u))-{h}
                sv=set(through(v))-{g}
                # Opposite corners.
                for (s0,t0),(s1,t1) in product(permutations(su,2),permutations(sv,2)):
                    complete_sides(meet(s0,s1),meet(t0,t1),s0,s1,t0,t1,c)
                # Adjacent corners. Their shared line through A is fixed.
                s0=cross(u,v)
                if s0 not in su&sv: continue
                for t0,t1 in product(su-{s0},sv-{s0}):
                    b=meet(t0,t1)
                    if not b or b==c: continue
                    a=meet(s0,cross(b,c))
                    if not a or a==c: continue
                    for s1 in set(through(a))-{s0,t0,t1,cross(b,c)}:
                        complete_sides(a,b,s0,s1,t0,t1,c)

    # The AB axis, both A sides and one B side are old-supported.
    for a in centers:
        for ab in through(a):
            for s0,s1 in combinations(set(through(a))-{ab},2):
                for t0 in set(LINES)-set(through(a)):
                    b=meet(ab,t0)
                    u,v=meet(s0,t0),meet(s1,t0)
                    if not b or not u or not v or len({a,b,u,v})!=4: continue
                    # A rich opposite-corner pair fixes the missing B side.
                    for known,target in ((u,s1),(v,s0)):
                        for h in RICHSET & (set(through(known))-{ab,s0,s1,t0}):
                            far=meet(h,target)
                            if not far or far==b: continue
                            t1=cross(b,far)
                            complete_sides(a,b,s0,s1,t0,t1)
                    # Otherwise C is a fresh rich-rich crossing on AB.
                    for c in rich_cross:
                        if c in (a,b) or side(ab,c): continue
                        for h,g in combinations((RICHSET & set(through(c)))-{ab,s0,s1,t0},2):
                            # Assign to distinct corners; the missing side is
                            # fixed unless both assigned corners are on t0.
                            for i,j in permutations(range(4),2):
                                hits=[]
                                for l,k in ((h,i),(g,j)):
                                    if k<2:
                                        if side(l,(u,v)[k]): break
                                    else:
                                        p=meet(l,(s0,s1)[k-2])
                                        if not p or p==b: break
                                        hits.append(cross(b,p))
                                else:
                                    if not hits:
                                        two.add((b,tuple(sorted((a,b,c,u,v))),tuple(sorted((s0,s1)))))
                                    elif len(set(hits))==1:
                                        complete_sides(a,b,s0,s1,t0,hits[0],c)
    return completed,one,two


def main():
    fixed,one,two=candidates()
    print("two-pencil fixed, one-mover, two-mover templates",len(fixed),len(one),len(two),flush=True)
    m0,m1,m2=(old_masks(i) for i in range(3))
    counts=Counter()
    for known in sorted(fixed):
        for old in remaining(known,m0):
            counts["fixed after old lines"]+=1
            assert min_balance(old+known)<=2
    for axis,known in sorted(one):
        for old in remaining(known,m1):
            counts["one moving after old lines"]+=1
            if min_balance(old+known)<=1: continue
            counts["one-variable line sweeps"]+=1
            assert not check_fixed_axis_pair(old,known,axis)
    for b,known,targets in sorted(two):
        for old in remaining(known,m2):
            counts["two moving after old lines"]+=1
            if min_balance(old+known)==0: continue
            counts["pencil sweeps"]+=1
            assert not pencil_may_pass(old,known,b,targets)
    print("deletion and geometry counts",dict(counts),"survivors",0)


if __name__=='__main__':
    main()
