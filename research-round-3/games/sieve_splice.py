"""Residue surgery for lengths 2kM+3, with only edge {1,3} of equal parity."""
from math import prod
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2] / 'research-round-2/games-sequences'))
from sieve_circles import check, circle


def splice(primes, k=1):
    M=prod(primes)
    assert M>3 and all(p%2 for p in primes) and k>=1
    coeff=[(M//p)*pow(M//p,-1,p) for p in primes]
    def inverse(t):
        return sum(c*(pow(t,-1,p) if t%p else 0) for p,c in zip(primes,coeff))%M
    t=sum(c*2 for p,c in zip(primes,coeff) if p==3)%M
    e=inverse(t)
    # Odd vertices use 0..M-1, even ones use M..2M-1.
    base=[]
    for j in range(M):
        x=2*j%M
        base.extend([x,M+inverse(x+1)])
    modified=base.copy()
    assert modified[:2]==[0,M+1] and e not in (1,inverse(2))
    modified[modified.index(M+e)]=M+2
    modified[1:1]=[M+e,3]
    walk=base*(k-1)+modified
    labels={x%M:x for x in range(3,2*M+3,2)}
    labels.update({M+x%M:x for x in range(2,2*M+2,2)})
    numbers=[]
    for v in walk:
        numbers.append(labels[v])
        labels[v]+=2*M
    i=next(i for i,v in enumerate(walk) if v==M+inverse(2) and walk[(i+1)%len(walk)]==3)
    j=(i+1)%len(numbers)
    first_three=numbers.index(3)
    numbers[j], numbers[first_three]=numbers[first_three],numbers[j]
    numbers.insert(i+1,1)
    return numbers


def factors(n):
    result=[]
    for p in range(3,n+1,2):
        if n%p==0:
            result.append(p)
            n//=p
            if n%p==0: return []
        if n==1: break
    return result


def main():
    assert circle(73,(5,7)) is None
    count=0
    for M in range(5,306,2):
        primes=factors(M)
        if not primes: continue
        for k in (1,2,3):
            values=splice(primes,k)
            check(2*k*M+3,M,values)
            count+=1
    print('verified cycles',count)
    print('M=35, n=73',*splice((5,7)))


if __name__=='__main__':
    main()
