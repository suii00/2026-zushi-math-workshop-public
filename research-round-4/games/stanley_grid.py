"""Bound a triangle of admissible pairs using only regularly spaced terms."""
from bisect import bisect_right
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'research-round-2/games-sequences'))
from stanley_doubling import sample


def grid_lower(a,n,cells):
    assert n%cells==0
    w=n//cells; starts=a[:n:w]; total=0
    for l in range(0,n,w):
        # For every j in this block, i >= q suffices for 2a_j - a_i < a_n.
        q=w*bisect_right(starts,2*a[l+w-1]-a[n])
        first=max(q,l)
        if first<l+w:
            total+=(l+w-first)*(first-q+l+w-1-q)//2
    return total


if __name__=='__main__':
    a,counts=sample(8192)
    print('k old-pairs-all-enter cutoff_2k min_dyadic_cells_for_1/20 P_lower P_exact')
    for k in [2**i for i in range(4,13)]:
        h,p,_=counts[k]; hh,pp,_=counts[2*k]
        assert grid_lower(a,2*k,2*k)==pp
        passes=[]
        for cells in [2**j for j in range(1,(2*k).bit_length())]:
            lower=grid_lower(a,2*k,cells)
            assert lower<=pp
            if 20*lower*h>=20*p*hh+h*hh: passes.append((cells,lower))
        print(k,2*a[k-1]<a[2*k],a[2*k],*passes[0],pp)
