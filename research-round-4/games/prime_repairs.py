"""Two-edge exchanges from the existing finite-sieve construction."""
from collections import Counter
from functools import lru_cache
from math import isqrt
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'problems/09-sun-prime-circle'))
from construct_circle import construct_circle


def sieve(limit):
    prime = bytearray(b'\1') * (limit + 1)
    prime[:2] = b'\0\0'
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((limit - p*p)//p + 1)
    return prime


@lru_cache(maxsize=65536)
def prime_by_division(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))


def edges(circle):
    return list(zip(circle, circle[1:] + circle[:1]))


def repair(start, prime, seed=0):
    rand = random.Random(seed)
    c = start.copy()
    n = len(c)
    hist = Counter()
    while True:
        bad = [i for i,(a,b) in enumerate(edges(c)) if not prime[a*b-1]]
        if not bad: return c, hist
        rand.shuffle(bad)
        # First try to cut two composite edges. Then allow a single prime edge to move.
        for partner_bad in (True, False):
            partners = bad if partner_bad else list(range(n))
            if not partner_bad: rand.shuffle(partners)
            for i in bad:
                for j in partners:
                    lo, hi = sorted((i,j))
                    if hi-lo in (0,1,n-1): continue
                    a,b,d,e = c[lo], c[lo+1], c[hi], c[(hi+1)%n]
                    if n%2 and ({a,b} == {1,3} or {d,e} == {1,3}): continue
                    if prime[a*d-1] and prime[b*e-1]:
                        c[lo+1:hi+1] = reversed(c[lo+1:hi+1])
                        hist['two' if partner_bad else 'one'] += 1
                        break
                else: continue
                break
            else: continue
            break
        else: return c, hist


def main():
    sizes = [*range(60,201), 421, 733, 1001, 1002, 1003, 1024, 1201]
    prime = sieve(max(sizes)**2)
    summary = Counter()
    for n in sizes:
        start = construct_circle(n, [3,5,7] if n>=420 else [3,5])
        initial = sum(not prime[a*b-1] for a,b in edges(start))
        best = len(start)+1
        for seed in range(8):
            c, hist = repair(start, prime, seed)
            remaining = sum(not prime_by_division(a*b-1) for a,b in edges(c))
            assert sorted(c) == list(range(1,n+1))
            assert n%2==0 or any({a,b}=={1,3} for a,b in edges(c))
            assert initial - 2*hist['two'] - hist['one'] == remaining
            if remaining < best: best, best_hist, best_circle = remaining, hist, c.copy()
            if not remaining: break
        assert best <= initial
        summary['full'] += best==0
        summary['strict_full'] += best==0 and not best_hist['one']
        summary['tested'] += 1
        if n == max(sizes):
            Path(__file__).with_name('circle-1201.txt').write_text(' '.join(map(str,best_circle))+'\n')
        print(n, initial, best_hist['two'], best_hist['one'], best)
    print(dict(summary))


if __name__ == '__main__':
    main()
