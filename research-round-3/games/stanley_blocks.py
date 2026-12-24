"""Count guaranteed and possible pair images using only the ends of index blocks."""
from fractions import Fraction
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2] / 'research-round-2/games-sequences'))
from stanley_doubling import sample


def bounds(terms, k, block_size):
    assert k % block_size == 0
    next_term = terms[k]
    bounds_lo = bounds_hi = 0
    ranges = [(terms[i],terms[i+block_size-1]) for i in range(0,k,block_size)]
    for j,(right_lo,right_hi) in enumerate(ranges):
        for i,(left_lo,left_hi) in enumerate(ranges[:j+1]):
            pairs = block_size**2 if i<j else block_size*(block_size-1)//2
            if 2*right_hi-left_lo < next_term:
                bounds_lo += pairs
            if 2*right_lo-left_hi < next_term:
                bounds_hi += pairs
    return bounds_lo,bounds_hi


def main():
    terms, exact = sample(8192)
    certificates=[]
    for j in range(4,13):
        k=2**j
        for h in (2**i for i in range(j+1)):
            b=k//h
            _,old= bounds(terms,k,b)
            new,_= bounds(terms,2*k,b)
            assert new<=exact[2*k][1] and exact[k][1]<=old
            lower=Fraction(new,exact[2*k][0])-Fraction(old,exact[k][0])
            if lower>0:
                print('k, blocks per k, lower bound, exact difference:',k,h,lower,
                      Fraction(exact[2*k][1],exact[2*k][0])-Fraction(exact[k][1],exact[k][0]))
                break
        else:
            raise AssertionError('no dyadic certificate')
        step=max(k//64,1)
        upper=bounds(terms,k,step)[1]
        lower=bounds(terms,2*k,step)[0]
        certificates.append((Fraction(lower,exact[2*k][0])-Fraction(upper,exact[k][0]),k))
    print('minimum using at most 64 blocks per k:',min(certificates))


if __name__ == '__main__':
    main()
