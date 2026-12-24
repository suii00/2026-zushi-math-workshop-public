"""Exact two-point repair of the six additions to Table 3."""
from fractions import Fraction
from collections import defaultdict
from itertools import combinations,combinations_with_replacement,product

from audit_low_usefulness import OLD,cross,side
from audit_sharpness15 import affine,integer_vector
from sixteen_four_collinear_outside15 import intervals


VALUED = ((-4,4,1),(4,4,1),(0,-8,1),(-961,-961,158),(0,2,1),(1,-1,1))


def old_lines(points):
    return {line:sum(side(line,p) for p in points)
            for line in {cross(p,q) for p,q in combinations(points,2)}}


def sign(x):
    return (x>0)-(x<0)


def orient(p,q,r):
    a,b,c = p
    d,e,f = q
    x,y,z = r
    return sign((b*f-c*e)*x+(c*d-a*f)*y+(a*e-b*d)*z)


def parameter(line):
    a,b,c = line
    p = (Fraction(-c,a),Fraction(0)) if a else (Fraction(0),Fraction(-c,b))
    return p,(b,-a)


def coordinate(origin,direction,t):
    return integer_vector((origin[0]+t*direction[0],origin[1]+t*direction[1],1))


def short_cells(points,lines):
    relevant = tuple((line,d) for line,d in lines.items() if abs(d)<=3)
    mandatory = tuple((line,sign(d)) for line,d in relevant if abs(d)==1)
    fixed = frozenset(points)
    seen = set()
    for axis in lines:
        p,v = parameter(axis)
        cuts = set()
        for a,b,c in lines:
            delta = a*v[0]+b*v[1]
            if delta:
                cuts.add(-(a*p[0]+b*p[1]+c)/delta)
        for lo,hi,t in intervals(cuts):
            q = coordinate(p,v,t)
            if q in fixed or any(need*side(line,q)<0 for line,need in mandatory):
                continue
            if lo==hi and q in seen:
                continue
            if lo==hi:
                seen.add(q)
            imbalance = tuple(sum(orient(q,a,b) for b in points) for a in points)
            if any(not d for d in imbalance):
                continue
            profile = tuple(side(line,q) for line,_ in relevant)
            yield axis,lo,hi,t,q,imbalance,profile


def compatible_base(cells,lines):
    relevant = tuple(d for d in lines.values() if abs(d)<=3)
    profiles = defaultdict(list)
    for cell in cells:
        profiles[cell[-1]].append(cell)
    for (p,left),(q,right) in combinations_with_replacement(profiles.items(),2):
        if not all(abs(d+s+t)>=2 for d,s,t in zip(relevant,p,q)):
            continue
        pairs = combinations_with_replacement(left,2) if p==q else product(left,right)
        for a,b in pairs:
            if a[1]==a[2] and b[1]==b[2] and a[4]==b[4]:
                continue
            yield a,b


def wedge(u,v):
    return u[0]*v[1]-u[1]*v[0]


def delta(u,v):
    return u[0]-v[0],u[1]-v[1]


def advance(p,v,t):
    return p[0]+t*v[0],p[1]+t*v[1]


def reciprocal_interval(origin,direction,center,lo,hi,sample):
    x = (center[0]-origin[0])/direction[0] if direction[0] else (center[1]-origin[1])/direction[1]
    assert (lo is not None and x<=lo) or (hi is not None and x>=hi)
    direction_sign = sign(sample-x)
    assert direction_sign

    def invert(t):
        if t is None:
            return Fraction(0)
        return None if t==x else 1/(t-x)

    return (invert(hi),invert(lo)),direction_sign


def determinant_forms(a,b,points):
    first,second = a[0],b[0]
    p,v = parameter(first)
    q,w = parameter(second)
    fixed_a,fixed_b = a[1]==a[2],b[1]==b[2]
    if not fixed_a and not fixed_b and (jac := wedge(v,w)):
        center = affine(cross(first,second))
        domain_x,sx = reciprocal_interval(p,v,center,*a[1:4])
        domain_y,sy = reciprocal_interval(q,w,center,*b[1:4])
        scale = sign(jac)*sx*sy
        forms = []
        for old in points:
            r = delta(affine(old),center)
            forms.append((-scale*wedge(r,w)/jac,-scale*wedge(v,r)/jac,Fraction(scale)))
        def locations(x,y):
            return advance(center,v,1/x),advance(center,w,1/y)
    else:
        domain_x,domain_y = a[1:3],b[1:3]
        if fixed_a:
            p,v = affine(a[4]),(0,0)
            domain_x = (Fraction(0),Fraction(0))
        if fixed_b:
            q,w = affine(b[4]),(0,0)
            domain_y = (Fraction(0),Fraction(0))
        assert not wedge(v,w)
        forms = []
        for old in points:
            r = affine(old)
            qp,rp = delta(q,p),delta(r,p)
            forms.append((-wedge(qp,v)-wedge(v,rp),wedge(w,rp),wedge(qp,rp)))
        def locations(x,y):
            return advance(p,v,x),advance(q,w,y)
    return tuple(forms),domain_x,domain_y,locations


def arrangement(forms,domain_x,domain_y):
    left,right = domain_x
    bottom,top = domain_y
    lines = {form for form in forms if any(form[:2])}
    lines.update((Fraction(0),Fraction(1),-y) for y in domain_y if y is not None)
    x_cuts = {-c/a for a,b,c in lines if a and not b}
    for (a,b,c),(d,e,f) in combinations(lines,2):
        if jac := a*e-b*d:
            x_cuts.add((b*f-c*e)/jac)
    x_values = (left,) if left==right and left is not None else (x for _,_,x in intervals(x_cuts,left,right))
    for x in x_values:
        y_cuts = {-(a*x+c)/b for a,b,c in lines if b}
        y_values = (bottom,) if bottom==top and bottom is not None else (
            y for _,_,y in intervals(y_cuts,bottom,top))
        for y in y_values:
            yield x,y


def complete(points,a,b):
    allowed = tuple(frozenset(s for s in (-1,0,1) if abs(d-s)>=2 and abs(e+s)>=2)
                    for d,e in zip(a[5],b[5]))
    if any(not signs for signs in allowed):
        return None,False
    if sum(max(s) for s in allowed)<2 and sum(min(s) for s in allowed)>-2:
        return None,False
    forms,x_range,y_range,locations = determinant_forms(a,b,points)
    for x,y in arrangement(forms,x_range,y_range):
        signs = tuple(sign(a*x+b*y+c) for a,b,c in forms)
        if abs(sum(signs))>=2 and all(s in allow for s,allow in zip(signs,allowed)):
            return tuple(integer_vector((*q,1)) for q in locations(x,y)),True
    return None,True


def no_augmentation():
    frame = OLD+VALUED
    equations = tuple(tuple(sign(d)*u for u in line) for line,d in old_lines(frame).items() if abs(d)==2)
    chosen = ((-1,-1,0),(21,-4,-8),(-1,1,0))
    assert set(chosen)<=set(equations)
    weights = 17,2,25
    total = tuple(sum(w*line[i] for w,line in zip(weights,chosen)) for i in range(3))
    assert total==(0,0,-16)
    print('fixed 27-point obstruction',chosen,weights,total,flush=True)


def main():
    no_augmentation()
    unresolved = []
    for dropped,omitted in enumerate(VALUED):
        points = OLD+tuple(q for q in VALUED if q!=omitted)
        lines = old_lines(points)
        cells = tuple(short_cells(points,lines))
        pairs = tuple(compatible_base(cells,lines))
        tested = 0
        for a,b in pairs:
            result,touched = complete(points,a,b)
            tested += touched
            if result:
                fixed = points+result
                assert len(set(fixed))==28 and min(map(abs,old_lines(fixed).values()))>=2
                unresolved.append((dropped,result))
        print('dropped',dropped,'cells',len(cells),'base-compatible pairs',len(pairs),
              'pairs passing individual mixed-line signs',tested,flush=True)
    print('successful repairs',unresolved)
    assert not unresolved


if __name__=='__main__':
    main()
