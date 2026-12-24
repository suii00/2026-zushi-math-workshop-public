"""Finite checks for the window lemma, phase arithmetic and square counts."""
from itertools import product


def windows(w, k):
    return [w[i:i+k] for i in range(len(w)-k+1)]


def check_core(w, k):
    factors = windows(w, k)
    q = len(set(factors))
    if q >= min(k,len(factors)):
        return 0
    repeats = [i for i,v in enumerate(factors) if factors.count(v)>1]
    i, j = repeats[0], repeats[-1]
    core = w[i:j+k]
    border = len(w)-len(core)
    d = next(h for h in range(1,len(core)+1) if core[h:] == core[:-h])
    assert border+d <= q
    return 1


def square_count(w):
    pref = [0]
    for c in w:
        pref.append(pref[-1]+(c == '1'))
    return len({w[i:i+2*h] for h in range(1,len(w)//2+1)
                for i in range(len(w)-2*h+1)
                if pref[i]+pref[i+2*h] == 2*pref[i+h]})


if __name__ == '__main__':
    cases = 0
    for m in range(1,15):
        for w in product('01', repeat=m):
            cases += sum(check_core(w,k) for k in range(1,m+1))
    print('low-complexity window cases', cases)
    phase_cases = 0
    for p in range(1,61):
        for d in range(1,p+1):
            for m in range(p+d, 6*p+1):
                u,r = divmod(m,2*d)
                ordinary = (u-1)*p*d+min(p*d, p*r+1)
                aligned = sum(min(k,d,m-k+1) for k in range(2,m+1,2) if k%(2*d))
                assert 2*(aligned+ordinary) >= p*(m-d-1)
                phase_cases += 1
    print('periodic core parameter triples',phase_cases)
    for p, mmax in [(2,12),(3,8),(4,7)]:
        options = [''.join(b) for b in product('01',repeat=p) if b.count('1')==p//2]
        tested = 0
        for m in range(1,mmax+1):
            for tiles in product(options, repeat=m):
                assert 2*square_count(''.join(tiles)) >= p*(m-p-1)
                tested += 1
        print('binary block length',p,'max blocks',mmax,'tested',tested)
