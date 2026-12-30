"""Enumerate short examples directly, without the composition rules."""

from functools import cache
from itertools import combinations, product

from check_prescribed_small import bits


def inspect(n, edges, totals):
    full = (1 << n)-1
    nbr = [0]*(full+1)
    for i, j in edges:
        a, b = 1 << i, 1 << j
        nbr[a] |= b
        nbr[b] |= a
    for v in range(1, full+1):
        a = v & -v
        nbr[v] = nbr[a] | nbr[v-a]

    def components(v):
        while v:
            c = v & -v
            while nbr[c] & v & ~c:
                c |= nbr[c] & v
            yield c
            v -= c

    if next(components(full)) != full:
        return
    totals[0] += 1
    indep = [a for a in range(1, full+1) if not nbr[a] & a]
    alpha = max(a.bit_count() for a in indep)

    @cache
    def play(v):
        if not nbr[v] & v:
            return v.bit_count()
        return max(play(v-a-b+c) for b in bits(v) for a in bits(nbr[b] & v)
                   for c in bits(nbr[b] & ~v))

    @cache
    def starts(x):
        return play(full-x), max(play(full-x-y) for y in bits(nbr[x]))

    def choices(c):
        yield from bits(c)
        for a, b in combinations(bits(c), 2):
            if a & nbr[b]:
                yield a+b

    for t in indep:
        s = nbr[t]
        d = s
        while d and (nbr[d] & t).bit_count() > d.bit_count():
            d = (d-1) & s
        if d:
            continue
        rest = list(components(full-t-s))
        if any(c.bit_count() == 1 for c in rest):
            continue
        delta = t.bit_count()-s.bit_count()
        prior = new = 0
        for selected in product(*(choices(c) for c in rest)):
            vertices = t+s+sum(selected)
            if next(components(vertices)) != vertices:
                continue
            new |= vertices
            single = sum(a for a in selected if a.bit_count() == 1)
            if single == sum(selected):
                prior |= vertices
            for x in bits(vertices):
                f, g = starts(x)
                e = bool(single & x)
                eta = bool(t & x) and nbr[x].bit_count() == 1
                assert f+g >= alpha+delta-1+e
                assert 2*min(alpha+1-f, alpha-1-g) <= alpha-delta+eta
                if (x & s) or ((x & t) and not eta):
                    assert 2*(alpha-1-g) <= alpha-delta
                totals[1] += 1
                totals[2] += single != sum(selected)
                totals[3] += f+g == alpha+delta-1+e
        totals[4] += (new & ~prior).bit_count()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for n in range(2, 7):
        edges = list(combinations(range(n), 2))
        counts = [0]*5
        for mask in range(1 << len(edges)):
            inspect(n, (edges[e.bit_length()-1] for e in bits(mask)), counts)
        print(n, *counts)
    counts = [0]*5
    inspect(9, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (3, 5),
                (1, 6), (6, 7), (6, 8)], counts)
    print(9, *counts)
