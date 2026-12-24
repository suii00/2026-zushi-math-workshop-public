"""Threefold-symmetric 28-point extensions of every original Table 3 point."""
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations,combinations_with_replacement
from math import gcd

from audit_low_usefulness import OLD
from audit_sharpness15 import affine,equation,evaluate,integer_vector
from all_original28_frame15 import arrangement
from sixteen_four_collinear_outside15 import intervals


def rotate(v):
    x,y = v
    return (-x+y)/2,(-3*x-y)/2


def oriented_ray(v):
    x,y = v
    d = gcd(x.numerator*y.denominator,y.numerator*x.denominator)
    return x.numerator*y.denominator//d,y.numerator*x.denominator//d


def product_metric(p,q):
    return 3*p[0]*q[0]+p[1]*q[1]


def symmetry_bounds(old):
    shifts = Counter((x-u,y-v) for x,y in old for u,v in old if (x,y)!=(u,v))
    centers = Counter((x+u,y+v) for x,y in old for u,v in old)
    max_reflection = 0
    for p,q in combinations(old,2):
        midpoint = tuple((u+v)/2 for u,v in zip(p,q))
        normal = tuple(v-u for u,v in zip(p,q))
        divisor = product_metric(normal,normal)
        count = 0
        for r in old:
            delta = tuple(c-d for c,d in zip(r,midpoint))
            t = 2*product_metric(delta,normal)/divisor
            count += tuple(c-t*d for c,d in zip(r,normal)) in old
        max_reflection = max(max_reflection,count)
    maxima = max(shifts.values()),max(centers.values()),max_reflection
    print('original overlap under nonzero translations, half-turns and reflections',maxima)
    assert max(maxima)<14


def old_rays(old):
    weights = Counter(map(oriented_ray,old))
    result = []
    for ray,n in weights.items():
        v = tuple(map(Fraction,ray))
        orbit = ray,oriented_ray(rotate(v)),oriented_ray(rotate(rotate(v)))
        if n>weights[(-ray[0],-ray[1])] and ray==min(orbit):
            result.append(ray)
    return tuple(sorted(result))


def radius_cells(old,ray,rows):
    v = tuple(map(Fraction,ray))
    axes = v,rotate(v),rotate(rotate(v))
    cuts = set()
    for a,b,c in rows:
        for x,y in axes:
            if (s := a*x+b*y) and (t := -c/s)>0:
                cuts.add(t)
    cells = []
    for lo,hi,t in intervals(cuts,Fraction(0)):
        if any((t*x,t*y) in old for x,y in axes):
            continue
        scores = tuple(sum((value>0)-(value<0) for x,y in axes if (value := evaluate(l,(t*x,t*y))))
                       for l in rows)
        cells.append((lo,hi,t,scores))
    cells.sort(key=lambda cell:cell[2])
    return axes,tuple(cells)


def candidates(old,ray,rows):
    axes,cells = radius_cells(old,ray,rows)
    start = tuple(d for d in rows.values())
    surviving_old = 0
    survivors = []
    x,y = tuple(map(Fraction,ray))
    carrier = equation((Fraction(0),Fraction(0)),(x,y))
    fixed = [Fraction(0)]
    fixed.extend(u/x if x else v/y for u,v in old if not evaluate(carrier,(u,v)))
    balance = abs(sum((ev>0)-(ev<0) for p in old if (ev := evaluate(carrier,p))))
    for a,b in combinations_with_replacement(cells,2):
        if a[1]==a[0] and a==b:
            continue
        if all(abs(d+u+v)>=2 for d,u,v in zip(start,a[-1],b[-1])):
            surviving_old += 1
            if balance!=2:
                continue
            radial = sorted((*fixed,a[2],b[2]))
            # Two points within one open cell may exchange positions but have the
            # same nonradial eligibility. In this case both consecutive ranks must work.
            rank_a = radial.index(a[2])
            rank_b = radial.index(b[2]) if a!=b else rank_a+1
            if a[0]!=a[1] and abs(2*rank_a+1-len(radial))<=balance:
                continue
            if b[0]!=b[1] and abs(2*rank_b+1-len(radial))<=balance:
                continue
            survivors.append((a,b))
    return axes,len(cells),surviving_old,survivors


def determinant_forms(old,axes):
    fixed = [(*p,(0,0,1)) for p in sorted(old)] + [(0,0,(0,0,1))]
    points = (*fixed,*((*p,(1,0,0)) for p in axes),*((*p,(0,1,0)) for p in axes))
    indices = {pair:i for i,pair in enumerate(combinations(range(len(points)),2))}
    rows = defaultdict(Counter)
    for i,j,k in combinations(range(len(points)),3):
        a,b,c = points[i],points[j],points[k]
        weights = (b[0]*c[1]-b[1]*c[0],c[0]*a[1]-c[1]*a[0],a[0]*b[1]-a[1]*b[0])
        values = tuple(sum(w*p[2][m] for w,p in zip(weights,(a,b,c))) for m in range(3))
        if not any(values):
            continue
        form = integer_vector(values)
        direction = 1 if next(u for u in form if u)>0 else -1
        form = tuple(u*direction for u in form)
        rows[form][indices[i,j]] += direction
        rows[form][indices[i,k]] -= direction
        rows[form][indices[j,k]] += direction
    return len(indices),{l:tuple((i,n) for i,n in values.items() if n) for l,values in rows.items()}


def reciprocal(cell):
    lo,hi = cell[:2]
    return Fraction(0) if hi is None else 1/hi,None if lo==0 else 1/lo


def extreme(line,rectangle,upper):
    total = line[2]
    for coefficient,bounds in zip(line[:2],rectangle):
        if not coefficient:
            continue
        value = bounds[int((coefficient>0)==upper)]
        if value is None:
            return None
        total += coefficient*value
    return total


def solve(count,forms,a,b):
    domain = reciprocal(a),reciprocal(b)
    fixed = [0]*count
    change = [0]*count
    moving = {}
    for line,values in forms.items():
        lo = extreme(line,domain,False)
        hi = extreme(line,domain,True)
        if lo is not None and lo>0:
            for i,v in values:
                fixed[i] += v
        elif hi is not None and hi<0:
            for i,v in values:
                fixed[i] -= v
        elif lo!=0 or hi!=0:
            moving[line] = values
            for i,v in values:
                change[i] += abs(v)
    if any(abs(d)+width<2 for d,width in zip(fixed,change)):
        return None,False
    for x,y in arrangement((*moving,(1,-1,0)),*domain):
        if x<=y:
            continue
        current = fixed[:]
        for (a,b,c),contributions in moving.items():
            value = a*x+b*y+c
            for i,u in contributions:
                current[i] += u*((value>0)-(value<0))
        if all(abs(d)>=2 for d in current):
            return (1/x,1/y),True
    return None,True


def main():
    old = frozenset(map(affine,OLD))
    zero = (Fraction(0),Fraction(0))
    assert zero not in old and {rotate(p) for p in old}==old
    symmetry_bounds(old)
    rows = {line:sum((ev>0)-(ev<0) for p in (*old,zero) if (ev := evaluate(line,p)))
            for line in {equation(p,q) for p,q in combinations(old,2)}}
    print('old radial ray types',old_rays(old))
    witnesses = []
    for ray in old_rays(old):
        axes,cells,surviving_old,pairs = candidates(old,ray,rows)
        count,forms = determinant_forms(old,axes)
        tested = 0
        for a,b in pairs:
            witness,active = solve(count,forms,a,b)
            tested += active
            if witness:
                t,u = witness
                points = (*old,zero,*((x*r,y*r) for x,y in axes for r in (t,u)))
                assert len(set(points))==28
                lines = {equation(p,q) for p,q in combinations(points,2)}
                assert all(abs(sum((v>0)-(v<0) for p in points if (v := evaluate(l,p))))>=2
                           for l in lines)
                witnesses.append((ray,witness))
        print(ray,'radii cells',cells,'pairs surviving all original lines',surviving_old,
              'after radial pivot',len(pairs),'after affine sign bounds',tested,flush=True)
    print('symmetric extensions',witnesses[:10])
    assert not witnesses


if __name__=='__main__':
    main()
