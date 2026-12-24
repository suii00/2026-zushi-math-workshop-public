"""Bound the number of admissible pairs by endpoint rectangles of a monotone grid."""
from fractions import Fraction
from pathlib import Path
import sys
def bounds(a,k,bins):
    w=max(1,k//bins)
    assert k%w==0
    low=high=uncertain=0
    for j in range(0,k,w):
        for i in range(0,j+1,w):
            size=w*w if i<j else w*(w-1)//2
            least=2*a[j]-a[i+w-1];greatest=2*a[j+w-1]-a[i]
            if greatest<a[k]:low+=size
            if least<a[k]:high+=size
            if least<a[k]<=greatest: uncertain+=1
    return low,high,uncertain
def read_terms(path):
    a=list(map(int,Path(path).read_text().split()));assert len(a)==65537 and a[-1]==118015337
    return a
def lower(a,k,bins):
    old=bounds(a,k,bins);new=bounds(a,2*k,2*bins)
    return Fraction(new[0],a[2*k]-2*k-3)-Fraction(old[1],a[k]-k-3)
if __name__=='__main__':
    a=read_terms(sys.argv[1])
    for g in (64,128,256):
        d=lower(a,32768,g);print('k',32768,'old bins',g,'lower',d,'clears 607/9990:',d>=Fraction(607,9990))
