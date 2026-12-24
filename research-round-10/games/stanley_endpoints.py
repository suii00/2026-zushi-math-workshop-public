"""Count index pairs between the two monotone threshold envelopes."""
from bisect import bisect_right
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'research-round-7/games'))
from grid import read_terms
a = read_terms(sys.argv[1])


def bounds(k, width):
    lower = upper = 0
    for l in range(0, k, width):
        r = min(k, l+width) - 1
        first = bisect_right(a, 2*a[l] - a[k], 0, l)
        last = bisect_right(a, 2*a[r] - a[k], 0, r)
        n = r-l+1
        # Each row j contributes j-L(j), with first <= L(j) <= last.
        tri = (l+r)*n//2
        lower += tri - n*last
        upper += tri - n*first
    assert upper-lower <= width*(k-1)
    return lower, upper


def holes(k):
    return a[k] - k - 3


for k in (2**s for s in range(4,16)):
    exact = Fraction(bounds(2*k,1)[0], holes(2*k)) - Fraction(bounds(k,1)[0], holes(k))
    for b in (2**j for j in range(k.bit_length())):
        width = k // b
        lo2, hi2 = bounds(2*k,width)
        lo, hi = bounds(k,width)
        certified = Fraction(lo2,holes(2*k)) - Fraction(hi,holes(k))
        assert certified <= exact
        if certified >= Fraction(607,9990):
            print('k',k,'first passing dyadic bin count',b,'width',width,'lower',certified,'exact',exact)
            break
    else:
        raise AssertionError(k)
