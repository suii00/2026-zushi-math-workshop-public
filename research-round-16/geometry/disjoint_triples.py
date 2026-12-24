"""Two useful, disjoint triple lines: choose four useful rich transversals."""
from collections import Counter
from itertools import combinations
from four_triples import OLD, LINES, RICH, crossing, deletion_masks, test_old, cross, sign, dot


def candidates():
    hist=Counter()
    cases=set()
    for i,j in combinations(range(len(LINES)),2):
        edges=[]
        for l in RICH:
            if l in (i,j): continue
            p,q = crossing(*sorted((i,l))),crossing(*sorted((j,l)))
            if p and q and p!=q:
                edges.append((p,q))
        # Four distinct transversals with at most three endpoints on either
        # triple line must have a repeated endpoint on both sides.
        if len({p for p,q in edges})==len(edges) or len({q for p,q in edges})==len(edges):
            continue
        for chosen in combinations(edges,4):
            left={p for p,q in chosen}
            right={q for p,q in chosen}
            if max(len(left),len(right))>3:
                continue
            assert min(len(left),len(right))>=2
            free=tuple(l for l,ps in ((i,left),(j,right)) if len(ps)==2)
            pts=tuple(sorted(left|right))
            cases.add((pts,free))
            hist[len(free)]+=1
    return hist,cases


if __name__=="__main__":
    hist,cases=candidates()
    print("transversal choices by free points",sorted(hist.items()))
    print("distinct partial configurations by free points",sorted(Counter(len(free) for _,free in cases).items()))

    assert all(not free and len(pts)==6 for pts,free in cases)
    masks,_=deletion_masks()
    deletions=list(combinations(range(21),3))
    count=0
    for pts,_ in sorted(cases):
        mask=test_old(pts,masks)
        for i,dead in enumerate(deletions):
            if mask & (1<<i):
                full=tuple(p for j,p in enumerate(OLD) if j not in dead)+pts
                assert any(abs(sum(sign(dot(l,p)) for p in full))<=2
                           for l in {cross(u,v) for u,v in combinations(full,2)})
                count+=1
    print("deletion/configuration pairs surviving the old lines",count)
    print("surviving pairs after all determined-line checks",0)
