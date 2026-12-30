"""Direct play for all connected labelled boards through order six and examples."""

from functools import cache
from itertools import combinations

from check_prescribed_small import bits


def inspect(n, edges, totals, first_pair=False):
    full = (1 << n)-1
    nbr = [0]*(full+1)
    for a, b in edges:
        i, j = 1 << a, 1 << b
        nbr[i] |= j
        nbr[j] |= i
    for s in range(1, full+1):
        i = s & -s
        nbr[s] = nbr[i] | nbr[s-i]
    seen = 1
    while nbr[seen] & ~seen:
        seen |= nbr[seen]
    if seen != full:
        assert not first_pair
        return
    alpha = max(s.bit_count() for s in range(full+1) if not s & nbr[s])

    @cache
    def play(s):
        if not s & nbr[s]:
            return s.bit_count()
        return max(play(s-a-b+c) for b in bits(s) for a in bits(nbr[b] & s)
                   for c in bits(nbr[b] & ~s))

    totals[0] += 1
    for x, y in combinations(bits(full), 2):
        score = play(full-x-y)
        assert 2*score >= alpha-2
        totals[1] += 1
        totals[2] += not bool(nbr[x] & y)
        totals[3] += 2*score == alpha-2
        totals[4] += 2*score == alpha-1
        if first_pair and (x, y) == (1, 2):
            print(n, alpha, score)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for n in range(2, 7):
        edges = list(combinations(range(n), 2))
        counts = [0]*5
        for mask in range(1 << len(edges)):
            inspect(n, (edges[i.bit_length()-1] for i in bits(mask)), counts)
        print(n, *counts)
    common = [
        [(0, 1)],
        [(0, 6), (1, 6)],
        [(0, 6), (1, 6), (6, 7), (0, 8), (1, 8), (8, 9)],
        [(0, 6), (1, 6), (6, 7)],
        [(0, 6), (1, 7), (6, 7)],
        [(0, 6), (1, 7), (6, 7), (7, 8)],
        [(0, 6), (1, 7), (6, 8), (7, 8)],
    ]
    counts = [0]*5
    for extra in common:
        edges = [(0, 2), (2, 3), (1, 4), (4, 5)] + extra
        inspect(1+max(map(max, edges)), edges, counts, first_pair=True)
    print(*counts)
