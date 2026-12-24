"""Verify carrier signatures, encoded rank geometry and completed subset orbits."""
import argparse
from collections import Counter
from fractions import Fraction
from math import comb
from pathlib import Path

from audit_collinear_all_original15 import carriers,old_data,sign
from audit_low_usefulness import OLD
from audit_sharpness15 import affine,equation,evaluate,integer_vector


def homogeneous(point):
    return integer_vector((*point,1))


def past(axis):
    a,b,_ = axis
    return (b,-a) if (b,-a)>(0,0) else (-b,a)


def signs(axis,finite,rich):
    a,b,c = axis
    vertical = not b
    if (a if vertical else b)<0:
        a,b,c = -a,-b,-c
    forward = past((a,b,c))
    drift = tuple(sign(x*forward[0]+y*forward[1]) for x,y,_ in rich)
    neg = zero = 0
    for i,(x,y,z) in enumerate(finite):
        v = a*x+b*y+c*z
        if v<0:
            neg |= 1 << i
        elif not v:
            zero |= 1 << i
    return vertical,drift,neg,zero


def expected_rows(axis,olds,rich_rows):
    a,b,c = axis
    ahead = past(axis)
    hits = []
    for i,((x,y,z),ordered) in enumerate(rich_rows):
        w = a*y-b*x
        if not w:
            continue
        p = Fraction(b*z-c*y,w),Fraction(c*x-a*z,w)
        if p in olds:
            continue
        rank = sum(q<p for q in ordered)
        dr = sign(x*ahead[0]+y*ahead[1])
        hits.append((p,i,rank,dr))
    groups = {p:j for j,p in enumerate(sorted({p for p,_,_,_ in hits}))}
    return tuple((groups[p],i,r,s) for p,i,r,s in sorted(hits))


def audit_geometry(path):
    _,_,_,finite,rich = old_data()
    frozen = tuple(homogeneous(p) for p in finite)
    expected = {signs(integer_vector(axis),frozen,rich) for axis,_ in carriers(finite,rich)}
    olds = tuple(map(affine,OLD))
    rows = path.read_text().splitlines()
    n,g = map(int,rows[0].split())
    assert n==21 and g==18
    rich_rows = []
    for row in rows[1:1+g]:
        positives,s,*ids = map(int,row.split())
        assert len(ids)==s
        ordered = tuple(olds[i] for i in ids)
        line = equation(ordered[0],ordered[-1])
        assert line in rich
        assert ordered==tuple(sorted(p for p in olds if not evaluate(line,p)))
        assert positives==sum(1 << i for i,p in enumerate(olds) if evaluate(line,p)>0)
        rich_rows.append((line,ordered))
    assert len({l for l,_ in rich_rows})==g
    existing,axes = set(),set()
    for row in rows[1+g:]:
        a,b,c,pos,on,n,*data = map(int,row.split())
        axis = a,b,c
        values = tuple(evaluate(axis,p) for p in olds)
        assert pos==sum(1 << i for i,v in enumerate(values) if v>0)
        assert on==sum(1 << i for i,v in enumerate(values) if not v)
        assert len(data)==4*n
        hits = tuple(tuple(data[j:j+4]) for j in range(0,len(data),4))
        assert hits==expected_rows(axis,olds,rich_rows)
        assert axis not in axes
        axes.add(axis)
        existing.add(signs(axis,frozen,rich))
    print('encoded carriers',len(axes),'affine sign classes',len(existing),'missing or extra classes',
          len(expected-existing),len(existing-expected),flush=True)
    assert existing==expected
    return axes


def orbit_keys():
    olds = tuple(map(affine,OLD))
    turns = tuple(olds.index(((y-x)/2,(-3*x-y)/2)) for x,y in olds)
    squares = tuple(turns[i] for i in turns)
    assert all(i!=turns[i] and turns[squares[i]]==i for i in range(21))

    def build(permutation):
        return tuple(tuple(sum(1 << permutation[start+j] for j in range(7) if pattern & (1 << j))
                           for pattern in range(128)) for start in (0,7,14))

    first,second = map(build,(turns,squares))

    def canonical(mask):
        a,b,c = mask&127,(mask>>7)&127,mask>>14
        return min(mask,first[0][a]|first[1][b]|first[2][c],second[0][a]|second[1][b]|second[2][c])

    return canonical


def audit_subsets(directory,axes):
    orbit = orbit_keys()
    size_table = []
    survivor_counts = Counter()
    for k in range(21):
        count = 21-k
        expected = (comb(21,count)+2*(comb(7,count//3) if count%3==0 else 0))//3
        rows = list(map(int,(directory/f'retained-{k}').read_text().splitlines()))
        assert len(rows)==expected and all(0<mask<1<<21 and bin(mask).count('1')==count for mask in rows)
        assert len({orbit(mask) for mask in rows})==expected
        subset = set(rows)
        examined = set()
        survivors = {}
        with (directory/f'ranks-{k}').open() as log:
            for row in log:
                keep,odd,*tally = map(int,row.split())
                assert odd in (0,1) and len(tally)==4 and sum(tally)==34560
                assert (keep,odd) not in examined and keep in subset
                examined.add((keep,odd))
                if tally[-1]:
                    survivors[(keep,odd)] = tally[-1]
        assert len(examined)==2*expected,(k,len(examined),2*expected)
        surviving_axes = set()
        counted = Counter()
        with (directory/f'survivors-{k}').open() as log:
            for row in log:
                keep,odd,*equation = map(int,row.split())
                axis = tuple(equation)
                assert axis in axes and (keep,odd,axis) not in surviving_axes
                surviving_axes.add((keep,odd,axis))
                counted[keep,odd] += 1
                survivor_counts[odd] += 1
        assert counted==survivors
        size_table.append(expected)
    print('subset orbits for each deletion count',size_table)
    print('nonempty subset orbits and audited parity rows',sum(size_table),2*sum(size_table))
    print('recorded old-rank survivors by parity',tuple(survivor_counts[odd] for odd in (0,1)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path)
    parser.add_argument('--geometry-only',action='store_true')
    args = parser.parse_args()
    axes = audit_geometry(args.directory/'geometry')
    if not args.geometry_only:
        audit_subsets(args.directory,axes)


if __name__=='__main__':
    main()
