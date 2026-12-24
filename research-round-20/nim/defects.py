"""Check exact reverse-mex defects on reached cycles and abstract zero words."""
from collections import Counter
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
from sys import path

path.insert(0, str(Path(__file__).resolve().parents[2] / 'research-round-18' / 'pass'))
from reverse_mex import grundy_cycle, failures, mex


def least_period(word):
    return next(d for d in range(1,len(word)+1)
                if len(word) % d == 0 and word[:d] * (len(word)//d) == word)


def check_word(moves, word):
    a,b,c = moves
    p = len(word)
    q = least_period([v == 0 for v in word])
    bad, defect, _ = failures(moves, [], word)
    if (b+c) % q == 0:
        assert lcm(q,2*a) % p == 0
        if p != q:
            assert any(all(word[j] for j in range(i,p,gcd(a,p)))
                       for i in range(gcd(a,p)))
        evens = set()
        for w, v in enumerate(word):
            if v:
                continue
            d = next(j for j in range(1,p+1) if word[(w-a*j) % p] == 0)
            if d >= 4 and d % 2 == 0:
                evens.add(w)
        assert {w for w,_,_ in bad} == evens
        assert set(defect) == {((w-a) % p,3,2) for w in evens}
    if (a+c) % q == 0:
        assert not bad and not defect
    return q, bad, defect


def reached(limit):
    tally = Counter()
    for moves in combinations(range(1,limit+1), 3):
        a,b,c = moves
        prefix, word = grundy_cycle(moves)
        q, bad, defects = check_word(moves, word)
        tally['rules'] += 1
        if (b+c) % q == 0:
            tally['q divides b+c'] += 1
            tally['defect sites for q dividing b+c'] += len(defects)
            tally['period mismatch for q dividing b+c'] += (len(word) != q)
        if not prefix:
            assert set(defects) == {((w-a) % len(word),3,2) for w,_,_ in bad}
            tally['pure'] += 1
            tally['pure with defects'] += bool(defects)
            if (a+b) % q == 0:
                assert not bad
            if a == 1 or c == a+b:
                assert not bad
    print(f'largest move <= {limit}:', dict(tally))


def abstract(limit):
    # Only residues matter. For each kernel, independently assign 2 and 3
    # to all free sites and test the actual forward mex equations.
    tally = Counter()
    for p in range(2, limit+1):
        mask = (1 << p) - 1

        def shift(bits, n):
            n %= p
            return ((bits << n) | (bits >> (p-n))) & mask

        for b in range(1,p):
            for zero in range(1,mask):
                side = shift(zero,b) | shift(zero,-b)
                if side & zero:
                    continue
                for a in range(1,p):
                    ones = shift(zero,a)
                    if (ones | side) != mask ^ zero:
                        continue
                    assert shift(zero,-a) | side == mask ^ zero
                    tally['zero words'] += 1
                    free = [i for i in range(p) if not ((zero | ones) >> i) & 1]
                    word = [(ones >> i) & 1 for i in range(p)]
                    moves = a,p+b,3*p-b
                    for bits in range(1 << len(free)):
                        for j,i in enumerate(free):
                            word[i] = 2 + ((bits >> j) & 1)
                        if any(v != mex(word[(i-s)%p] for s in moves)
                               for i,v in enumerate(word)):
                            continue
                        if least_period(word) != p:
                            continue
                        check_word(moves, word)
                        tally['least-period words'] += 1
                        tally['period mismatch'] += least_period([v == 0 for v in word]) != p
                        if any(all(word[j] for j in range(i,p,gcd(a,p)))
                               for i in range(gcd(a,p))):
                            tally['with zero-free orbit'] += 1
    print(f'abstract residues with b+c = 0 mod p, p <= {limit}:', dict(tally))


def sharpness():
    for m in range(1,100,2):
        moves = 2*m, 4*m+1, 8*m-1
        word = [i//2 % 2 if i % 2 == 0 else 2 + i//(2*m) for i in range(4*m)]
        assert least_period(word) == 4*m
        assert all(v == mex(word[(i-s) % len(word)] for s in moves)
                   for i,v in enumerate(word))
        assert check_word(moves,word) == (4,[],[])
    print('sharp abstract family: 50 odd m through 99, periods 4 and 4m')


if __name__ == '__main__':
    reached(60)
    abstract(14)
    sharpness()
