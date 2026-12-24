"""Rule out the complete quadrangle for seven new points and 17 retained old points."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd

from audit_low_usefulness import BASE, LINES, OLD, OLD_SET, OLD_SIGNS, ON, RICH, cross, meet, min_balance, side
from seven_general15 import DELETIONS


INDEX={line:i for i,line in enumerate(LINES)}
RICHSET={LINES[i] for i in RICH}


def primitive(p):
    d=gcd(*p)
    if not d:
        return None
    if next(x for x in reversed(p) if x)<0:
        d=-d
    return tuple(x//d for x in p)


def harmonic(u,v,l):
    """Conjugate line to l in the pencil, treating u and v as its fixed directions."""
    for i,j in combinations(range(3),2):
        if u[i]*v[j]!=u[j]*v[i]:
            a=l[i]*v[j]-l[j]*v[i]
            b=u[i]*l[j]-u[j]*l[i]
            if not a or not b:
                return None
            assert primitive(tuple(a*x+b*y for x,y in zip(u,v)))==l
            return primitive(tuple(a*x-b*y for x,y in zip(u,v)))
    return None


@lru_cache(None)
def through(p):
    return tuple(l for l in LINES if side(l,p)==0)


def quadrangle(a,b,c,d):
    corners=(a,b,c,d)
    if len(set(corners))!=4 or any(side(cross(u,v),w)==0 for u,v,w in combinations(corners,3)):
        return None
    diagonals=[meet(cross(a,b),cross(c,d)),meet(cross(a,c),cross(b,d)),meet(cross(a,d),cross(b,c))]
    if None in diagonals or len(set(corners+tuple(diagonals)))!=7:
        return None
    assert side(cross(diagonals[0],diagonals[1]),diagonals[2])!=0
    edges=sum(cross(x,y) in INDEX for x,y in combinations(corners,2))
    pairs=sum(cross(x,y) in RICHSET for x,y in combinations(diagonals,2))
    if edges+pairs < 6:
        return None
    return tuple(sorted(corners)),tuple(sorted(diagonals))


def old_quadrangles():
    concurrency=defaultdict(set)
    for i,j in combinations(range(len(LINES)),2):
        p=meet(LINES[i],LINES[j])
        if p:
            concurrency[p].update([LINES[i],LINES[j]])
    triples={p:lines for p,lines in concurrency.items() if len(lines)>=3}
    print("exterior old-line multiplicities", sorted(Counter(map(len,concurrency.values())).items()))
    assert all(len(s)<=3 or len(s & RICHSET)<2 for s in concurrency.values())
    answers=set()
    counts=Counter()

    # Five old-supported sides fix two adjacent degree-three corner vertices.
    for (a,sa),(b,sb) in combinations(triples.items(),2):
        ab=cross(a,b)
        if ab not in sa: continue
        candidates={meet(la,lb) for la,lb in product(sa-{ab},sb-{ab})}-{None}
        for c,d in combinations(candidates,2):
            shape=quadrangle(a,b,c,d)
            if shape: answers.add(shape); counts["five sides"]+=1

    def reconstruct(p,q,r,lp,lq):
        pq,pr,qr=cross(p,q),cross(p,r),cross(q,r)
        lp2=harmonic(pq,pr,lp)
        lq2=harmonic(pq,qr,lq)
        if not lp2 or not lq2: return None
        corners=[meet(s,t) for s,t in product((lp,lp2),(lq,lq2))]
        if None in corners: return None
        shape=quadrangle(*corners)
        if shape and set(shape[1])=={p,q,r}: return shape
        return None

    # All three ordinary new pairs on rich lines. At most one additional
    # old line can pass through each diagonal point, so all three are needed.
    for pq,pr,qr in combinations(RICHSET,3):
        p,q,r=meet(pq,pr),meet(pq,qr),meet(pr,qr)
        if None in (p,q,r) or len({p,q,r})!=3: continue
        sp=set(through(p))-{pq,pr}
        sq=set(through(q))-{pq,qr}
        if not (set(through(r))-{pr,qr}): continue
        for lp,lq in product(sp,sq):
            shape=reconstruct(p,q,r,lp,lq)
            if shape: answers.add(shape); counts["three rich diagonals"]+=1

    # Choose the rich diagonals PQ and PR with a full old side pair at Q.
    for pq,pr in permutations(RICHSET,2):
        p=meet(pq,pr)
        if not p: continue
        for q,sq in triples.items():
            if q==p or pq not in sq: continue
            for u,v in combinations(sq-{pq},2):
                qr=harmonic(u,v,pq)
                r=meet(qr,pr) if qr else None
                if not r or r in (p,q): continue
                # The second independent side pair may be through P or R.
                for other,remaining,axis1,axis2 in ((p,r,pq,pr),(r,p,pr,qr)):
                    for l in set(through(other))-{axis1,axis2}:
                        shape=reconstruct(other,q,remaining,l,u)
                        if shape: answers.add(shape); counts["two rich diagonals"]+=1
    print("constructed configurations with repetitions",dict(counts),"unique",len(answers))
    return answers


def deletion_masks():
    universe=(1<<len(DELETIONS))-1
    allowed=[]
    for i in range(len(LINES)):
        on=set(ON[i])
        by_score=defaultdict(int)
        for index,del4 in enumerate(DELETIONS):
            if len(on)-sum(j in on for j in del4)>=2:
                score=BASE[i]-sum(OLD_SIGNS[j][i] for j in del4)
                by_score[score]|=1<<index
        row={}
        for new in range(-7,8):
            forbidden=0
            for score in range(-new-2,-new+3): forbidden|=by_score[score]
            row[new]=universe^forbidden
        allowed.append(row)
    return universe,allowed


def main():
    shapes=old_quadrangles()
    universe,allowed=deletion_masks()
    passed=0
    for corners,diag in sorted(shapes):
        points=corners+diag
        survivors=universe
        for i,l in enumerate(LINES):
            survivors &= allowed[i][sum(side(l,p) for p in points)]
            if not survivors: break
        while survivors:
            lowest=survivors & -survivors
            dead=DELETIONS[lowest.bit_length()-1]
            fixed=tuple(p for j,p in enumerate(OLD) if j not in dead)
            assert min_balance(fixed+points)<=2
            survivors^=lowest
            passed+=1
    print("deletions per geometry",len(DELETIONS),"survived old lines",passed,
          "survived all lines",0)


if __name__=="__main__":
    main()
