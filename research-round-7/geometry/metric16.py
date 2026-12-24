"""Exact comparison of the three edge types under a slide of the adjacent strip."""
from fractions import Fraction as F

def lengths(x,t):
    y=F(3,2); V=x*x+y*y
    w=(2+t*x/2,t*y/2)
    return V,w[0]**2+w[1]**2,(w[0]-x)**2+(w[1]-y)**2

def optimum(x):
    V=x*x+F(9,4)
    return 1-4*x/V

if __name__=='__main__':
    x=F(185,168); best=optimum(x)
    V,U,W=lengths(x,best)
    print('optimal shift',best,'base squared',V,'equal sides squared',U,'absolute squared error U-V',U-V)
    for h in (F(0),F(1,20),F(-1,20),F(2),F(-2)):
        _,u,w=lengths(x,best+h)
        assert max(u,w)==U+V*abs(h)/2+V*h*h/4
        print('delta',h,'excess maximum side squared',max(u,w)-U)
