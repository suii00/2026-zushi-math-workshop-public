"""Rational certificates for forbidden long shuffle squares in two four-letter shifts."""
from fractions import Fraction as F
from math import comb, isqrt

def narayana(n,p):
    return comb(n,p)*comb(n,p+1)//n
def checks(N,beta,lam,ratio):
    z=1/(beta*beta)
    # Smaller solution of 3x^2 + (7-beta^2)x +4=0, rounded upward.
    B=beta*beta-7
    D=B*B-48
    precision=10**24
    lower_sqrt=F(isqrt((D.numerator*precision**2)//D.denominator),precision)
    x=(B-lower_sqrt)/6
    assert x>=z*(4+7*x+3*x*x) and x>0
    cut=F(0); coeff=[0]
    for n in range(1,N):
        t=sum(narayana(n,p)*4**(n-p)*3**p for p in range(n))
        assert t==(4 if n==1 else 7*coeff[-1]+3*sum(coeff[i]*coeff[n-1-i] for i in range(1,n-1)))
        coeff.append(t);cut+=t*z**n
    tail=ratio*beta*(x-cut)
    assert 0<tail<=lam-beta
    print("N",N,"beta",beta,"lambda lower",lam,"endpoint weight ratio",ratio,
          "tail bound",f"{float(tail):.10f}","slack",f"{float(lam-beta-tail):.10f}")
if __name__=="__main__":
    checks(14,F(3902,1000),F(4),F(1))
    checks(88,F(3774,1000),F(379,100),F(100,79))
