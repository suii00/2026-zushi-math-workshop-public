"""Exhaustive check of the bonus for a matching on occupied outside vertices."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations


def subsets(z):
    t = z
    while True:
        yield t
        if t == 0:
            return
        t = (t-1) & z


def verify(n, edges, tally, example=None):
    full = (1 << n)-1
    adj = {1 << i: set() for i in range(n)}
    for i, j in edges:
        adj[1 << i].add(1 << j)
        adj[1 << j].add(1 << i)
    jumps = [(a | b, c) for b, row in adj.items() for a, c in permutations(row, 2)]

    @cache
    def value(p):
        return max([value(p ^ x ^ y) for x, y in jumps if p & x == x and not p & y]
                   or [p.bit_count()])

    @cache
    def rank(s):
        if not s:
            return 0
        b = s & -s
        return max([rank(s-b)] + [1+rank(s-b-c) for c in adj[b] if c & s])

    if example:
        a, j = example
        assert rank(a) == 0 and rank(j) == 1 and not a & j
        assert a.bit_count()-2*j.bit_count()+rank(j) == value(a | j)
        print('sharp', a.bit_count(), j.bit_count(), rank(j), value(a | j))
        return
    tally['graphs'] += 1
    for p in subsets(full):
        f = value(p)
        for a in subsets(p):
            if rank(a):
                continue
            j = p ^ a
            b = rank(j)
            s = a.bit_count()-2*j.bit_count()+b
            if s > f:
                raise ValueError((edges, a, j, s, f))
            tally['cases'] += 1
            if b:
                tally['improvement'] += 1
                if s == f:
                    tally['sharp'] += 1


def main():
    tally = Counter()
    for n in range(1, 7):
        pairs = list(combinations(range(n), 2))
        for k in range(len(pairs)+1):
            for edges in combinations(pairs, k):
                verify(n, edges, tally)
    print(dict(tally))
    edges = [(0, 1), (2, 3), (2, 4), (2, 5), (0, 3), (0, 6), (0, 7), (1, 8), (1, 9)]
    verify(10, edges, tally, (((1 << 10)-1) ^ 7, 3))


if __name__ == '__main__':
    main()
