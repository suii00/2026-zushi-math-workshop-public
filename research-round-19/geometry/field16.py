"""Exact arithmetic in Q[t]/(t^4-12) for the sharp field-degree example."""
from fractions import Fraction as F


def scale(v, x):
    return tuple(a*x for a in v)


def mul(v,w):
    out = [F(0)]*4
    for i,a in enumerate(v):
        for j,b in enumerate(w):
            out[(i+j)%4] += a*b*(12 if i+j>=4 else 1)
    return tuple(out)


one = (1,0,0,0)
s = (0,1,0,0)
root3 = scale(mul(s,s),F(1,2))
height = mul(s,root3)
assert mul(root3,root3) == scale(one,3)
assert mul(s,height) == scale(one,6)
assert mul(height,height) == scale(mul(s,s),3)
assert mul(scale(s,2),scale(s,2)) == scale(root3,8)
assert 12 % 3 == 0 and 12 % 9 != 0
print('positive real t with t^4=12: sqrt(3)=t^2/2, triangle area=6, altitude squared=3t^2')
print('the squared base vector equals 8 sqrt(3), Eisenstein at 3, degree 4')
