"""Locate the exact cut-event chamber at the regular tetrahedron metric."""
from fractions import Fraction as F
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"research-round-6/geometry"))
import strip16 as strip

def target_side(q):
    # target² = 8 sqrt(3)/9 - 1. Comparison uses only rational arithmetic.
    if q<0: return -1
    d = (9*(q*q+1))**2-192
    return (d>0)-(d<0)

if __name__ == "__main__":
    x0,y0 = strip.LOW
    vertices = {v for p in strip.material() for v in p}
    slopes = {(F(x)-x0+off)/(y-y0) for x,y in vertices if y!=y0 for off in (2*strip.N,-2*strip.N)}
    assert all(x not in {x0+2*strip.N,x0-2*strip.N} for x,y in vertices if y==y0)
    low = max(q for q in slopes if target_side(q)<0)
    high = min(q for q in slopes if target_side(q)>0)
    assert not any(target_side(q)==0 for q in slopes)
    # The finite list of horizontal periods covers every cell meeting the strip.
    heights = (min(y for _,y in vertices),max(y for _,y in vertices))
    assert heights == (-42,126)
    for q in (low,high):
        for y in heights:
            middle = x0+q*(y-y0)
            assert middle-2*strip.N>0 and middle+2*strip.N<6*strip.N
    original = strip.SLOPE
    mid = (low+high)/2
    print("exact chamber for target",low,high,"original",original,"same chamber",low<original<high)
    print("events strictly between original and target",sum((q>original and target_side(q)<0) or
          (q<original and target_side(q)>0) for q in slopes))
    print("rational witness",mid)
    strip.SLOPE=mid
    strip.LEFT=x0-mid*y0-2*strip.N
    strip.side.cache_clear()
    strip.disk()
