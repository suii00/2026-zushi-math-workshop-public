from pathlib import Path
from fractions import Fraction
import sys
root=Path(__file__).resolve().parents[2];sys.path.insert(0,str(root/'research-round-7/games'))
from grid import lower,read_terms
a=read_terms(sys.argv[1]);threshold=Fraction(607,9990)
for e in range(4,16):
    k=2**e
    for g in (2**i for i in range(e+1)):
        score=lower(a,k,g)
        if score>=threshold:
            print(k,'smallest dyadic old bins',g,'score',score)
            break
    else:raise ArithmeticError(k)
