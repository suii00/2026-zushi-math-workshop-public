"""Finite algebraic candidates for the best direct triangular period basis."""
from fractions import Fraction as F
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-7/geometry'))
from metric16 import lengths,optimum

def x(k): return F(17+84*k,168)

def bound(k):
    v,u,w=lengths(x(k),optimum(x(k)))
    return max(v,u,w)

if __name__=='__main__':
    best=bound(2)
    print('cap offset x=17/168+k/2; target maximum squared',best)
    cand=[]
    for k in range(-5,6):
        print(k,'x',x(k),'max edge squared',bound(k))
        if bound(k)<=best:cand.append(k)
    assert cand==[2] and abs(x(-5))>2 and abs(x(5))>2 and best<4
    print('unique minimum on all integers is k=2')
