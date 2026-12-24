"""Check the final event sweep from independently reconstructed affine data."""
import argparse
from collections import Counter,defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from pathlib import Path

from audit_low_usefulness import OLD
from audit_sharpness15 import affine,equation,evaluate
from audit_sixteen_general15 import intersection


ORIGINAL = tuple(map(affine,OLD))
RICH = tuple(sorted(l for l in {equation(p,q) for p,q in combinations(ORIGINAL,2)}
                    if sum(not evaluate(l,p) for p in ORIGINAL)>=3))


def sign(x):
    return (x>0)-(x<0)


@cache
def event_geometry(axis):
    events = defaultdict(list)
    parallel = []
    a,b,c = axis
    point = (Fraction(-c,a),Fraction(0)) if a else (Fraction(0),Fraction(-c,b))
    forward = (b,-a)
    if forward<(0,0):
        forward = (-b,a)
    for i,p in enumerate(ORIGINAL):
        if not evaluate(axis,p):
            events[p].append(('old',i))
    for l in RICH:
        drift = sign(l[0]*forward[0]+l[1]*forward[1])
        old_signs = tuple(sign(evaluate(l,p)) for p in ORIGINAL)
        ordered = tuple(i for _,i in sorted((p,i) for i,p in enumerate(ORIGINAL) if not old_signs[i]))
        if not drift:
            d = sign(evaluate(l,point))
            if d:
                parallel.append((d,old_signs,ordered))
            continue
        hit = intersection(axis,l)
        assert hit is not None
        events[hit].append(('rich',(drift,old_signs,ordered)))
    return tuple(sorted(events.items())),tuple(parallel)


def active(ordered,keep):
    return tuple(i for i in ordered if keep & (1 << i))


def run(axis,keep,m,odd):
    d = abs(sum(sign(evaluate(axis,p)) for i,p in enumerate(ORIGINAL) if keep & (1 << i)))
    target = 2+odd
    if d<target:
        return False
    events,parallel = event_geometry(axis)
    kept = tuple(i for i in range(len(ORIGINAL)) if keep & (1 << i))
    old_on_axis = sum(not evaluate(axis,ORIGINAL[i]) for i in kept)
    axis_size = m+old_on_axis

    def axis_witness(index):
        return abs(2*index+1-axis_size)>=d+1-odd

    def mask_for(ordered,discrepancy,insert=None):
        if discrepancy<target:
            return 0
        size = len(ordered)+int(insert is not None)
        return sum(1 << i for j,i in enumerate(ordered)
                   if abs(2*(j+int(insert is not None and j>=insert))+1-size)>=discrepancy+1-odd)

    pivots = 0
    for drift,signs,order in parallel:
        ordered = active(order,keep)
        discrepancy = abs(sum(signs[i] for i in kept)+drift*m)
        if len(ordered)>=2 and discrepancy<target:
            return False
        pivots |= mask_for(ordered,discrepancy)
    states = {(0,pivots)}
    old_before = 0
    for p,data in events:
        fixed = tuple(payload for kind,payload in data if kind=='old')
        hits = []
        for kind,payload in data:
            if kind=='rich':
                drift,signs,order = payload
                ordered = active(order,keep)
                before = sum(ORIGINAL[i]<p for i in ordered)
                hits.append((drift,sum(signs[i] for i in kept),ordered,before))
        after = set()
        for used,pivots in states:
            for k in range(used,m+1):
                if k>used and not axis_witness(k-1+old_before):
                    break
                for extra in (0,1):
                    if extra and (fixed or k==m):
                        continue
                    current = pivots
                    if fixed and axis_witness(k+old_before):
                        for i in fixed:
                            current |= keep & (1 << i)
                    new_ok = not extra or axis_witness(k+old_before)
                    for drift,base,ordered,before in hits:
                        discrepancy = abs(base+drift*(m-2*k-extra))
                        size = len(ordered)+extra
                        if size>=2 and discrepancy<target:
                            break
                        current |= mask_for(ordered,discrepancy,before if extra else None)
                        if extra and discrepancy>=target and abs(2*before-len(ordered))>=discrepancy+1-odd:
                            new_ok = True
                    else:
                        if new_ok:
                            after.add((k+extra,current))
        old_before += sum(bool(keep & (1 << i)) for i in fixed)
        if not after:
            return False
        states = after
    return any(mask==keep and all(axis_witness(j+old_before) for j in range(k,m)) for k,mask in states)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('central_cases',type=Path)
    args = parser.parse_args()
    counts = Counter()
    remaining = []
    for row in args.central_cases.read_text().splitlines():
        keep,odd,a,b,c,m = map(int,row.split())
        counts[(len(ORIGINAL)-bin(keep).count('1'),odd)] += 1
        if run((a,b,c),keep,m,odd):
            remaining.append(row)
    print('central cases checked by deletions and parity',sorted(counts.items()))
    print('total central cases and survivors',sum(counts.values()),len(remaining))
    print('surviving cases',remaining[:10])
    assert not remaining


if __name__=='__main__':
    main()
