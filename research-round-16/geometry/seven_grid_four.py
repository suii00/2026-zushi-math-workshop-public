"""Five triple lines in a 3-by-2 grid: at least four old-supported triple lines."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product

from audit_low_usefulness import LINES, OLD, OLD_SET, cross, meet, min_balance, side
from seven_five_triples import old_masks, remaining
from seven_five_collinear15 import evaluate, raw_cross
from seven_six_triples import INDEX, RICHSET, through


def generate():
    fixed,pencils=set(),set()

    def put(points):
        if None not in points and len(set(points))==7:
            fixed.add(tuple(sorted(points)))

    def put_pencil(anchor,known,targets):
        if len(set(known))==5 and None not in known and anchor in known and len(set(targets))==2:
            pencils.add((anchor,tuple(sorted(known)),tuple(sorted(targets))))

    # All three rays and one transverse line U are old-supported.
    centers=set()
    for l,m in combinations(LINES,2):
        p=meet(l,m)
        if p and len(through(p))>=3: centers.add(p)
    for o in centers:
        for rays in combinations(through(o),3):
            for u in set(LINES)-set(through(o)):
                x=tuple(meet(u,s) for s in rays)
                if None in x: continue
                edges=[]
                for i,p in enumerate(x):
                    for h in RICHSET & (set(through(p))-{u,rays[i]}):
                        for j,r in enumerate(rays):
                            y=meet(h,r)
                            if i!=j and y and y!=o and y not in x: edges.append((h,j,y))
                for (h,j,y),(g,k,z) in combinations(edges,2):
                    if h==g: continue
                    if j==k:
                        if y==z:
                            put_pencil(y,(o,)+x+(y,),[q for i,q in enumerate(rays) if i!=j])
                    elif y!=z:
                        v=cross(y,z)
                        if v!=u and o not in (y,z) and side(v,o):
                            put((o,)+x+tuple(meet(v,r) for r in rays))

    # Both transverse lines U,V and two of the three rays are old-supported.
    # Assign the ends of each rich edge using its U label and V label.
    assignments=list(permutations([(i,j) for i in range(3) for j in range(3) if i!=j],2))
    for u,v in combinations(LINES,2):
        edges=[]
        for h in RICHSET-{u,v}:
            x,y=meet(u,h),meet(v,h)
            if x and y and x!=y and max(len(through(x)),len(through(y)))>=3:
                edges.append((x,y))
        for first,second in combinations(edges,2):
            for (i,j),(k,l) in assignments:
                x1,y1=first
                x2,y2=second
                if (i==k)!=(x1==x2) or (j==l)!=(y1==y2): continue
                xs={i:x1,k:x2}
                ys={j:y1,l:y2}
                choices=[]
                for t in range(2):
                    if t in xs and t in ys:
                        ray=cross(xs[t],ys[t])
                        candidates=(ray,) if ray in INDEX and ray not in (u,v) else ()
                    elif t in xs or t in ys:
                        p=xs[t] if t in xs else ys[t]
                        candidates=set(through(p))-{u,v}
                    else:
                        candidates=set(LINES)-{u,v}
                    choices.append(candidates)
                for a,b in product(*choices):
                    if a==b: continue
                    o=meet(a,b)
                    if not o or not side(u,o) or not side(v,o): continue
                    known=tuple(meet(axis,ray) for axis,ray in product((u,v),(a,b)))
                    if None in known or len(set(known))!=4: continue
                    if 2 not in xs and 2 not in ys:
                        put_pencil(o,(o,)+known,(u,v))
                        continue
                    p=xs.get(2,ys.get(2))
                    if p==o: continue
                    third=cross(o,p)
                    if third in (a,b,u,v): continue
                    x,y=meet(u,third),meet(v,third)
                    if (2 in xs and x!=xs[2]) or (2 in ys and y!=ys[2]): continue
                    put((o,)+known+(x,y))
    return fixed,pencils


def pencil_may_pass(old,fixed,anchor,targets):
    # Track every fixed determined line. Each new intersection is projective
    # linear in the pencil parameter, so zeros and poles partition RP^1.
    x,y,z=anchor
    base,step=(0,z,-y),(-z,0,x)
    points=old+fixed
    lines={cross(p,q) for p,q in combinations(points,2)}
    scores=[(l,sum(side(l,p) for p in points)) for l in lines]
    cuts=set()
    for l in targets:
        m,n=raw_cross(base,l),raw_cross(step,l)
        if n[2]: cuts.add(Fraction(-m[2],n[2]))
        for h in lines:
            if (v:=evaluate(h,n)): cuts.add(Fraction(-evaluate(h,m),v))
    # Any exceptional coincidence is evaluated separately. A variable axis
    # through a published point is permitted.
    collision=set(OLD)|set(fixed)
    p=cross(*targets)
    if p and p[2]: collision.add(p)
    for p in collision:
        if (v:=evaluate(step,p)): cuts.add(Fraction(-evaluate(base,p),v))
    roots=sorted(cuts)
    samples=[None,Fraction(0)] if not roots else [None,roots[0]-1,*roots,roots[-1]+1]
    samples.extend((a+b)/2 for a,b in zip(roots,roots[1:]))
    for t in samples:
        axis=step if t is None else tuple(t.denominator*a+t.numerator*b for a,b in zip(base,step))
        extra=tuple(cross(axis,l) for l in targets)
        if None in extra or any(not p[2] or p in OLD_SET or p in fixed for p in extra) or extra[0]==extra[1]: continue
        if all(abs(s+sum(side(l,p) for p in extra))>=3 for l,s in scores): return True
    return False


def main():
    fixed,pencils=generate()
    print("both choices of four old-supported lines: fixed grids",len(fixed),"pencils",len(pencils),flush=True)
    m0,m2=old_masks(0),old_masks(2)
    sizes=Counter()
    for grid in sorted(fixed):
        for old in remaining(grid,m0):
            sizes["fixed after old lines"]+=1
            assert min_balance(old+grid)<=2
    for o,known,targets in sorted(pencils):
        for old in remaining(known,m2):
            sizes["pencil after old lines"]+=1
            if min_balance(old+known)==0: continue
            sizes["real-line sweeps"]+=1
            assert not pencil_may_pass(old,known,o,targets), (old,known,o,targets)
    print("deletion and geometry counts",dict(sizes),"survivors",0)


if __name__=="__main__":
    main()
