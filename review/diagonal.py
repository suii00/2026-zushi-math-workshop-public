"""Finite premises for the all-odd-totals proof in games.md. Run at the repository root."""
import sys
from itertools import product
sys.path.insert(0, "problems/01-circular-nim")
from cn62 import is_p

small = [(1,3,1,6,1,7), (1,4,1,6,1,8), (1,3,1,8,2,8),
         (1,4,2,6,2,10), (1,4,1,9,1,11), (1,4,1,10,1,12),
         (1,3,1,11,1,14)]
assert [sum(x) for x in small] == list(range(19, 32, 2))
assert all(min(x) > 0 and is_p(x) for x in small)
L = {}
for x in product(*(range(v+1) for v in (1,3,2,31,1,31))):
    mask = 0
    for i, n in enumerate(x):
        if n:
            y = x[:i] + (n-1,) + x[i+1:]
            mask |= L[y] & ((1 << i) | (1 << ((i-1) % 6)))
    L[x] = mask or 127
assert all((m == 127) == is_p(x) for x, m in L.items())

def diagonal(h):
    return [L[a,b,c,h+max(d,0),e,h+max(-d,0)]
            for a,b,c,e,d in product(range(2),range(4),range(3),range(2),range(-8,9))]

assert diagonal(15) == diagonal(23)
assert all(L[1,3,2,t,1,t+4] == 127 for t in range(11,23))
print(len(L), len(diagonal(15)), "OK")
