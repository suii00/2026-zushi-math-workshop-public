"""Check Save10 price inequalities and count reduced trees without listing them."""

from collections import Counter
from math import comb

from check_eight_bounds import Phi


def reduced_counts():
    # A forest is indexed by (number of vertices, product of target
    # counts, product of counts excluding each child's root).
    forest = Counter({(0, 1, 1): 1})
    small = 0
    previous = 0
    direct = []
    for n in range(1, 20):
        trees = Counter()
        if n == 1:
            trees[1, 0] = 1
        elif n == 2:
            trees[1, 1] = 1
        else:
            for (size, a, b), count in forest.items():
                if size == n-1:
                    trees[a+b, a] += count
        total = sum(a*c for (a, b), c in trees.items())
        if n <= 16:
            small += total
        else:
            direct.append(total - (previous if n >= 18 else 0))
        previous = sum((a+b)*c for (a, b), c in trees.items())
        if n == 1:
            continue
        for (a, b), kinds in trees.items():
            for (size, x, y), count in list(forest.items()):
                for m in range(1, (18-size)//n + 1):
                    idx = (size+n*m, x*a**m, y*b**m)
                    forest[idx] += count*comb(kinds+m-1, m)
    assert small == 213354 and direct == [343651, 339691, 908970]
    print('profiles, direct targets before adding leaves', small, direct)
    parts = [1] + [0]*25
    for k in range(2, 17):
        for size in range(k, 26):
            parts[size] += parts[size-k]
    assert sum(parts[19:]) == 1508
    print('partitions', parts[19:])



def inequalities():
    p = Phi(1, 0)
    for b in range(17, 27):
        for s, cost in enumerate([0, 0, p, p+1, 2*p, 2*p+2]):
            assert p**(b-16+max(0, s-1)) + cost <= p**(b+s-16)
        for s in (6, 7):
            assert s*(5+3*(p-1)) <= 5*p**(b+s-16) - 5*p**(b-11)
        assert 8*(2+(p-1)) <= p**(b-8) - p**(b-11)
    assert 9*(7+4*(p-1)) <= 2*p**8
    assert 26*(7+4*(p-1)) <= 2*(1+p**10)
    for i in range(12, 17):
        assert p**(i-8)+7*(26-i) <= p**10
    assert p**5+p+84 <= 1+p**10
    assert p**5+12*14 <= p**11 and p**6+12*13 <= p**11
    last = 7
    for j, c in [(13, 12), (14, 20), (15, 33), (16, 54)]:
        assert p*((j-1)*last+1) <= c*j
        if j >= 14:
            assert p**(j-8)+c*j <= p**(2*j-16)
        last = c
    unsafe = []
    for n in range(20, 27):
        for r in range((n-1)//2+1):
            if Phi(0, r) <= 1+p**(n-17) and not (p*(r+1)-1 <= p**(n-16)):
                unsafe.append((n, r))
    assert unsafe == [(20, 4), (20, 5), (21, 7)]
    assert not (4*p <= 1+p**3)
    print('unsafe R-only entries', unsafe)


def short_words():
    p = Phi(1, 0)
    ready = ('SF', 'FS', 'FF', 'FE')
    short = ('', 'F', 'S', 'SS')
    # End occupation of the parent, immediate completion,
    # cheaper option for an only child.
    rows = [(0, 'FSS', 'FSS'), (0, 'SFR', 'SFR'), (1, 'SFRF', ''),
            (0, 'SFE', 'S'), (1, 'SF', 'SF'),
            (0, 'FE', ''), (1, 'FEF', 'F'),
            (0, 'FEF', 'F'), (1, 'FF', 'FF')]
    K = 3*p-1
    for z, w, v in rows:
        def price(word):
            return Phi(sum(x in 'FE' for x in word), sum(x in 'SR' for x in word)) - (p if z else 1)
        assert w.startswith(ready) and price(w) <= K
        assert v in short or (v.startswith(ready) and price(v) <= p**2)
    assert K <= p**3 and K+p**2 <= p**4 and K+p**4 <= p**5
    print('short-word price checks', len(rows))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without Python -O')
    reduced_counts()
    inequalities()
    short_words()
