"""Three.md. Direct ordinary jumps after opening one or two holes."""

from functools import cache
from itertools import combinations

from check_prescribed_small import bits


def inspect(size, edges, attachments, totals):
    # The component contains 0--1--2. Each extra star has two leaves.
    k = len(attachments)
    n = size + 3*k
    full = (1 << n)-1
    nbr = [0]*(full+1)

    def connect(i, j):
        nbr[1 << i] |= 1 << j
        nbr[1 << j] |= 1 << i

    for a, b in edges:
        connect(a, b)
    for j, a in enumerate(attachments):
        b = size+3*j
        connect(a, b)
        connect(b, b+1)
        connect(b, b+2)
    for v in range(1, full+1):
        a = v & -v
        nbr[v] = nbr[a] | nbr[v-a]
    c = 1
    while nbr[c] & ~c:
        c |= nbr[c]
    if c != full:
        return
    assert 2 & nbr[1] and 2 & nbr[4]
    alpha = max(v.bit_count() for v in range(full+1) if not v & nbr[v])
    totals[0] += 1

    @cache
    def play(v):
        if not nbr[v] & v:
            return v.bit_count()
        return max(play(v-a-b+c) for b in bits(v)
                   for a in bits(v & nbr[b]) for c in bits(nbr[b] & ~v))

    for i in [0, 1, 2, *range(size, n)]:
        x = 1 << i
        f = play(full-x)
        g = max(play(full-x-y) for y in bits(nbr[x]))
        assert f+g >= alpha+k-1
        assert 2*max(f, g+1) >= alpha+k
        if i >= size and (i-size) % 3 == 0:
            assert 2*g >= alpha+k-2
        totals[1] += 1
        totals[2] += f+g == alpha+k-1
        totals[3] += 2*max(f, g+1) == alpha+k
    play.cache_clear()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for size in (3, 4, 5):
        optional = sorted(set(combinations(range(size), 2)) - {(0, 1), (1, 2)})
        for attachments in [(0,), (0, 2), (0, 1, 2)]:
            if size == 5 and len(attachments) == 3:
                continue
            totals = [0]*4
            for mask in range(1 << len(optional)):
                edges = [(0, 1), (1, 2)]
                edges.extend(optional[b.bit_length()-1] for b in bits(mask))
                inspect(size, edges, attachments, totals)
            print(size, len(attachments), *totals)
