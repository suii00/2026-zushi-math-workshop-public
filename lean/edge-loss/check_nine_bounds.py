"""Check Save9 price inequalities and count reduced trees without listing them."""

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
    for n in range(1, 19):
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
        if n <= 15:
            small += total
        else:
            direct.append(total - (previous if n >= 17 else 0))
        previous = sum((a+b)*c for (a, b), c in trees.items())
        if n == 1:
            continue
        for (a, b), kinds in trees.items():
            for (size, x, y), count in list(forest.items()):
                for m in range(1, (17-size)//n + 1):
                    idx = (size+n*m, x*a**m, y*b**m)
                    forest[idx] += count*comb(kinds+m-1, m)
    assert small == 82344 and direct == [131010, 128407, 339691]
    print('profiles, direct targets before adding leaves', small, direct)
    parts = [1] + [0]*24
    for k in range(2, 16):
        for size in range(k, 25):
            parts[size] += parts[size-k]
    assert sum(parts[18:]) == 1213
    print('partitions', parts[18:])


def inequalities():
    p = Phi(1, 0)
    for b in range(16, 26):
        for s, cost in enumerate([0, 0, p, p+1, 2*p, 2*p+2]):
            assert p**(b-15+max(0, s-1)) + cost <= p**(b+s-15)
        assert 6*(5+3*(p-1)) <= 5*p**(b-9) - 5*p**(b-11)
    assert 8*(2+(p-1)) <= p**7
    assert 25*(7+4*(p-1)) <= 2*(1+p**10)
    assert p**7+7*13 <= p**10
    last = 7
    for j, c in [(13, 12), (14, 20), (15, 33)]:
        assert p*((j-1)*last+1) <= c*j
        assert p**7+c*j <= p**(2*j-15)
        last = c
    unsafe = []
    for n in range(19, 26):
        for r in range((n-1)//2+1):
            if Phi(0, r) <= 1+p**(n-16) and not (p*(r+1)-1 <= p**(n-15)):
                unsafe.append((n, r))
    assert unsafe == [(19, 4), (19, 5), (20, 7)]
    assert not (4*p <= 1+p**3)
    print('unsafe R-only entries', unsafe)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without Python -O')
    reduced_counts()
    inequalities()
