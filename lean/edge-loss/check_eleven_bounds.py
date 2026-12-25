"""Independent checks of the terminal estimates and the child transfers."""

from collections import Counter
from itertools import product
from math import comb

from check_eight_bounds import Phi


def reduced_counts():
    # The forest key records size and the products of the child counts
    # (unrestricted, respectively with unmarked child root).
    forests = Counter({(0, 1, 1): 1})
    small = previous = 0
    direct = []
    for n in range(1, 21):
        trees = Counter()
        if n == 1:
            trees[1, 0] = 1
        elif n == 2:
            trees[1, 1] = 1
        else:
            for (size, a, b), count in forests.items():
                if size == n-1:
                    trees[a+b, a] += count
        total = sum(a*c for (a, b), c in trees.items())
        if n <= 17:
            small += total
        else:
            direct.append(total - (previous if n >= 19 else 0))
        previous = sum((a+b)*c for (a, b), c in trees.items())
        if n == 1:
            continue
        for (a, b), kinds in trees.items():
            for (size, x, y), count in list(forests.items()):
                for m in range(1, (19-size)//n + 1):
                    idx = (size+n*m, x*a**m, y*b**m)
                    forests[idx] += count*comb(kinds+m-1, m)
    assert small == 557005 and direct == [904554, 908970, 2426799]
    print('profiles, direct targets before adding leaves', small, direct)
    parts = [1] + [0]*26
    for k in range(2, 18):
        for size in range(k, 27):
            parts[size] += parts[size-k]
    assert sum(parts[20:]) == 1881
    print('partitions', parts[20:])


def inequalities():
    p = Phi(1)
    C2 = 7+4*(p-1)
    C5 = 5+3*(p-1)
    for b in range(18, 28):
        for s, cost in enumerate([0, 0, p, p+1, 2*p, 2*p+2]):
            assert p**(b-17+max(0, s-1)) + cost <= p**(b+s-17)
        for s in (6, 7):
            assert s*C5 <= 5*p**(b+s-17) - 5*p**(b-18+s)
        assert 8*(2+(p-1)) <= p**(b-9) - p**(b-11)
        assert 9*C2 <= 2*p**(b-8) - 2*p**(b-11)
    assert 10*C2 <= 2*p**9
    assert 8*2*C5+19*5*C2 <= 10*(1+p**10)
    assert 27*C5 <= 5*(1+p**10)
    assert 9*C2 <= 2*46 and 8*C2+2*p <= 2*46 and 10*C5 <= 5*46
    assert p**9+46 <= p**10
    assert p*(91+1) <= 149 and p*(149+1) <= 243
    C = {12: 7, 13: 12, 14: 20, 15: 33, 16: 54, 17: 88}
    for j in range(13, 18):
        assert p*((j-1)*C[j-1]+1) <= j*C[j]
    for i in range(12, 18):
        for j in range(1, i+1):
            # Check the first permissible a and, after any exceptional
            # starting value, also the first regular one.
            start = max(27-i, j)
            for a in (start, start+1):
                if i == 17 and a == 10:
                    cost2 = 2*46
                elif j <= 11:
                    cost2 = C2*a
                elif j == 13 and a+i == 27:
                    cost2 = 2*84
                elif i == j == a and j in (14, 15):
                    cost2 = 2*(149 if j == 14 else 243)
                else:
                    cost2 = 2*C[j]*a
                assert 2*p**(i-8)+cost2 <= 2*p**(i+a-17)
    assert 23*p+2*p-2 <= 2*p**7
    unsafe = []
    for n in range(21, 28):
        for r in range((n-1)//2+1):
            if Phi(0, r) <= p+p**(n-18) and not (p*(r+1)-1 <= p**(n-17)):
                unsafe.append((n, r))
    assert unsafe == [(21, 4), (21, 5), (22, 7), (22, 8), (23, 11)]
    assert not (4*p <= p+p**3) and not (6*p <= p+p**4)
    print('unsafe R-only entries', unsafe)


def transfers():
    p = Phi(1)
    ready = ('FS', 'SF', 'FF', 'FE')

    def price(word):
        return Phi(sum(x in 'FE' for x in word), sum(x in 'SR' for x in word))

    def lift(word, z):
        parent = ''
        peg = 1
        for x in word:
            if x == 'R':
                if peg:
                    parent += 'E'
                peg = 1
            else:
                if not peg:
                    parent += 'F'
                parent += dict(F='S', S='', E='R')[x]
                peg = 0
        if peg != z:
            parent += 'F' if z else 'E'
        return parent

    count = 0
    for a, b in product(range(4), repeat=2):
        for head, text, donor, z in product(ready, product('FSER', repeat=a+b), 'ER', (0, 1)):
            left = ''.join(text[:a])
            right = ''.join(text[a:])
            original = head+left+'F'+donor+right
            if donor == 'R':
                transformed = head+'R'+left+'F'+right
                credit = Phi(0, 2)
            else:
                transformed = head+left+'S'+right
                credit = 2*p-1
            parent = lift(transformed, z)
            assert parent.startswith(ready)
            assert price(parent) <= p*(price(original)-credit+z-1)
            count += 1
    print('abstract transfer checks', count)
    # A donor is assigned either to the chosen F or just before
    # a non-R letter. An F may be used in both ways.
    options = [('F', 'F', ''), ('F', 'S', 'E'), ('S', 'S', ''),
               ('E', 'E', ''), ('R', 'R', '')]
    options += [(a, 'R'+b, c+'R') for a, b, c in options if a != 'R']
    count = both = 0
    for items in product(options, repeat=4):
        a, b, donors = (''.join(col) for col in zip(*items))
        if len(donors) < 2:
            continue
        credit = donors.count('E')*(2*p-1) + donors.count('R')*2
        for head, z in product(ready, (0, 1)):
            parent = lift(head+b, z)
            assert parent.startswith(ready)
            assert price(parent) <= p*(price(head+a+donors)-credit+z-1)
            count += 1
            both += any(text == 'ER' for _, _, text in items)
    print('multiple transfers', count, 'sharing a position', both)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without Python -O')
    reduced_counts()
    inequalities()
    transfers()
