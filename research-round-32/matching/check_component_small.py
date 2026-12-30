"""Check Component.md by exhaustive play, using each eligible independent set."""

from functools import cache
from itertools import combinations, product

from check_prescribed_small import bits


def inspect(n, edges, counts):
    full = (1 << n)-1
    nbr = [0]*(full+1)
    for i, j in edges:
        a, b = 1 << i, 1 << j
        nbr[a] |= b
        nbr[b] |= a
    for s in range(1, full+1):
        a = s & -s
        nbr[s] = nbr[a] | nbr[s-a]

    def components(s):
        while s:
            a = s & -s
            while nbr[a] & s & ~a:
                a |= nbr[a] & s
            yield a
            s -= a

    if next(components(full)) != full:
        return
    counts[0] += 1
    indep = [s for s in range(1, full+1) if not nbr[s] & s]
    alpha = max(s.bit_count() for s in indep)

    @cache
    def play(s):
        if not nbr[s] & s:
            return s.bit_count()
        return max(play(s-a-b+c) for b in bits(s) for a in bits(nbr[b] & s)
                   for c in bits(nbr[b] & ~s))

    @cache
    def pair(v):
        return play(full-v)+max(play(full-v-u) for u in bits(nbr[v]))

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
        lower = alpha+t.bit_count()-s.bit_count()-1
        joined = next(components(t+s)) == t+s
        for selected in product(*(bits(c) for c in rest)):
            p = sum(selected)
            chosen = t+s+p
            if next(components(chosen)) != chosen:
                continue
            for v in bits(chosen):
                target = lower+bool(v & p)
                assert pair(v) >= target
                counts[1] += 1
                counts[2] += bool(v & p)
                counts[3] += not joined
                counts[4] += pair(v) == target


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for n in range(2, 7):
        edges = list(combinations(range(n), 2))
        totals = [0]*5
        for mask in range(1 << len(edges)):
            inspect(n, (edges[e.bit_length()-1] for e in bits(mask)), totals)
        print(n, *totals)
    totals = [0]*5
    inspect(9, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (3, 5),
                (0, 6), (6, 7), (6, 8)], totals)
    print(9, *totals)
