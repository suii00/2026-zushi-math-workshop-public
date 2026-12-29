"""Test the converse by exhaustive matching and the finite torus bound."""
from collections import Counter
from itertools import permutations, product
from math import gcd
from random import Random


def instance(n, offsets):
    # Two Boolean kinds, large and small, n positions each.
    width = 4*n
    cross = [[] for _ in range(width)]
    for x in range(n):
        cross[2*x] = sorted({2*(n+(x+a) % n) for a in offsets})
    left = [[i]+sorted(cross[i])+[i ^ 1] for i in range(width)]
    right = [[j ^ 1]+[i for i, row in enumerate(cross) if j in row]+[j]
             for j in range(width)]
    return left, right


def enumerate_pairs(left, right):
    """Enumerate all matchings, including incomplete ones. Reject blocking edges."""
    sentinel = len(left)
    result = set()
    for match in product(*(row+[sentinel] for row in left)):
        inv = {j: i for i, j in enumerate(match) if j < sentinel}
        if len(inv) != sentinel-match.count(sentinel):
            continue
        if any(j not in inv or right[j].index(i) < right[j].index(inv[j])
               for i, row in enumerate(left)
               for j in (row if match[i] == sentinel else row[:row.index(match[i])])):
            continue
        result.add(match)
    return result


def converse():
    total = yes = 0
    for n in (1, 2):
        for code in range(1 << n):
            offsets = [a for a in range(n) if code >> a & 1]
            left, right = instance(n, offsets)
            # Include all local orders of the intermediate edges.
            sites = [row for row in left+right if len(row) > 3]
            for ranks in product(*(permutations(row[1:-1]) for row in sites)):
                for row, order in zip(sites, ranks):
                    row[1:-1] = order
                actual = enumerate_pairs(left, right)
                predicted = set()
                for bits in product((0, 1), repeat=2*n):
                    if all(bits[x] <= bits[n+(x+a) % n]
                           for x in range(n) for a in offsets):
                        predicted.add(tuple(i ^ bits[i//2] for i in range(4*n)))
                assert predicted == actual
                total += 1
                yes += len(actual)
    print('converse', total, yes)


def torus():
    rng = Random(31415)
    trials = yes = 0
    for d, m, s in [(1, 4, 3), (2, 2, 3), (1, 3, 4)]:
        coords = list(product(range(m), repeat=d))
        size = len(coords)
        full = (1 << size)-1
        def shifts(a):
            dest = [coords.index(tuple((u+v) % m for u, v in zip(x, a)))
                    for x in coords]
            return [sum(1 << j for i, j in enumerate(dest) if r >> i & 1)
                    for r in range(full+1)]
        vectors = list(product(range(-2, 3), repeat=d))
        table = {v: shifts(v) for v in vectors}
        for _ in range(150):
            frozen = {k: rng.choice(vectors[1:]) for k in range(s) if rng.randrange(2)}
            frozen = {k: v for k, v in frozen.items() if any(v)}
            arrows = [(i, j, table[rng.choice(vectors)])
                      for i in range(s) for j in range(i) for _ in range(rng.randrange(3))]
            bins = Counter()
            for bits in product(range(full+1), repeat=s):
                if any(table[v][bits[k]] != bits[k] for k, v in frozen.items()):
                    continue
                if all(move[bits[i]] & ~bits[j] == 0 for i, j, move in arrows):
                    bins[tuple(bits[k] for k in frozen)] += 1
            best = max(bins.values())
            constant = max(z for y, z in bins.items() if set(y) <= {0, full})
            exp = m**(d-1)*sum(gcd(m, *v) for v in frozen.values())
            assert best == constant and best <= bins.total() <= best << exp
            trials += 1
            yes += bins.total()
    print('torus', trials, yes)


if __name__ == '__main__':
    converse()
    torus()
