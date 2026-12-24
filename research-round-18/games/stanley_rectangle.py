"""Certify a fixed product of index ranges using only four endpoint values."""
from fractions import Fraction
from pathlib import Path
import sys
a=list(map(int,Path(sys.argv[1]).read_text().split()))
fail=[];tight=(Fraction(100),0);first_bad=None
for k in range(16,32769):
    cut=7*k//8
    count=(k+4)//5
    lo=2*a[cut]-a[count-1]
    hi=2*a[k-1]-a[0]
    assert lo>=a[k] and hi<a[2*k]
    h=a[2*k]-2*k-3
    size=count*(k-cut)
    assert size*40>=k*k
    tight=min(tight,(Fraction(size,h),k))
    if 8*size<h:fail.append(k)
    bigger=(k+3)//4
    if first_bad is None and 2*a[cut]-a[bigger-1]<a[k]:
        first_bad=(k,bigger-1,cut,2*a[cut]-a[bigger-1],a[k])
print('k=16..32768 fixed rectangle passes; normalized minimum',tight,
      'last k missing 1/8',fail[-1])
print('widen left range to a quarter: first bad (k,i,j,value,a[k])',first_bad)
