"""Bound the number of delayed old pairs by monotone endpoint counts."""
from bisect import bisect_right
from fractions import Fraction
from pathlib import Path
import sys

a = list(map(int, Path(sys.argv[1]).read_text().split()))
limits = [4, 8, 16]
below = {b: [] for b in limits}
minima = {b: (Fraction(1000), 0) for b in limits}
for k in range(16, 32769):
    assert 2*a[k-1]-a[0] < a[2*k]
    holes = a[2*k] - 2*k - 3
    for b in limits:
        cuts = [i*k//b for i in range(b+1)]
        lower = sum((r-l)*bisect_right(a, 2*a[l]-a[k], 0, l)
                    for l,r in zip(cuts, cuts[1:]))
        minima[b] = min(minima[b], (Fraction(lower, holes), k))
        if 8*lower < holes:
            below[b].append(k)
        if k <= 32:
            actual = sum(a[k] <= 2*a[j]-a[i] < a[2*k]
                         for j in range(k) for i in range(j))
            assert lower <= actual
            if k == b == 16:
                assert lower == actual == 29 and holes == 185
for b in limits:
    print('blocks',b,'minimum ratio and index',minima[b],
          'below 1/8',len(below[b]),'last',below[b][-1:] or None)
