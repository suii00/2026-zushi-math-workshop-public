"""Test which subsets of the new representations suffice in a dyadic step."""
from bisect import bisect_right
from fractions import Fraction
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'research-round-2/games-sequences'))
from stanley_doubling import sample, count_below


def parts(a, k, pairs, doubled):
    z=a[2*k]
    old=count_below(a,k,z)-pairs
    mixed=sum(k-bisect_right(a,2*a[j]-z,0,k) for j in range(k,2*k))
    fresh=sum(j-bisect_right(a,2*a[j]-z,k,j) for j in range(k,2*k))
    assert old+mixed+fresh==doubled-pairs
    return old,mixed,fresh


def main():
    a, counts=sample(8192)
    print('k H(k) H(2k) previously_late mixed both_new needed_for_1/20 mixed_surplus mixed+both_surplus')
    for k in [16,32,64,128,256,512,1024,2048,4096]:
        h,p,_=counts[k]
        hh,pp,_=counts[2*k]
        old,mixed,fresh=parts(a,k,p,pp)
        need=Fraction(p*(hh-h),h)+Fraction(hh,20)
        ceil=-(-need.numerator//need.denominator)
        print(k,h,hh,old,mixed,fresh,ceil,mixed-ceil,mixed+fresh-ceil)
    for k in range(16,257):
        h,p,_=counts[k]; hh,pp,_=counts[2*k]
        old,mixed,fresh=parts(a,k,p,pp)
        # Independent full pair enumeration for the first 25 eligible k.
        if k<=40:
            pairs=[(i,j) for j in range(2*k) for i in range(j) if 2*a[j]-a[i]<a[2*k]]
            assert old==sum(j<k and 2*a[j]-a[i]>=a[k] for i,j in pairs)
            assert mixed==sum(i<k<=j for i,j in pairs)
        if (mixed+fresh)*h < p*(hh-h):
            print('first k where both new-right-endpoint classes fail even for zero increment:',k,old,mixed,fresh)
            break

if __name__=='__main__':main()
