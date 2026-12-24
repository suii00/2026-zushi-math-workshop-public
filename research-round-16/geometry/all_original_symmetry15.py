"""Minimum extension sizes of the original Table 3 set for three symmetries."""
from collections import Counter
from fractions import Fraction

from audit_low_usefulness import OLD
from audit_sharpness15 import affine
from all_original28_symmetric15 import rotate,symmetry_bounds


def add(p,q):
    return p[0]+q[0],p[1]+q[1]


def translate(points,shift):
    return {add(p,shift) for p in points}


def main():
    old = frozenset(map(affine,OLD))
    symmetry_bounds(old)
    reflection = {(-x,y) for x,y in old}
    half_turn = {(-2-x,2-y) for x,y in old}
    assert len(old|reflection)==33 and len(old|half_turn)==37

    shifts = {(x-u,y-v) for x,y in old for u,v in old if (x,y)!=(u,v)}
    counts = Counter()
    for t in shifts:
        size = len(old | translate(old,t) | translate(old,add(t,rotate(t))))
        counts[size] += 1
    print('nonzero old differences by union size under an order-three rotation',sorted(counts.items()))
    assert min(counts)==49
    t = (Fraction(1),Fraction(0))
    assert len(old | translate(old,t) | translate(old,add(t,rotate(t))))==49
    print('sharp superset sizes, reflection, half-turn, displaced order three',33,37,49)


if __name__=='__main__':
    main()
