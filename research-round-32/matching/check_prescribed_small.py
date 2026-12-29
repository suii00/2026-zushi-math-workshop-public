"""Independent finite tests for Prescribed.md, using only graph definitions."""

from functools import cache
from itertools import combinations


def bits(s):
    while s:
        a = s & -s
        yield a
        s -= a


def check(n, example=None):
    full = (1 << n) - 1
    edges = list(combinations(bits(full), 2))

    def adjacency(mask):
        g = {v: 0 for v in bits(full)}
        for e in bits(mask):
            a, b = edges[e.bit_length()-1]
            g[a] |= b
            g[b] |= a
        return g

    @cache
    def stats(mask):
        g = adjacency(mask)

        @cache
        def matching(s):
            if not s:
                return 0
            a = s & -s
            return max([matching(s-a)] + [1+matching(s-a-b) for b in bits(g[a] & s)])

        alpha = delta = 0
        nbr = [0] * (full+1)
        for s in range(1, full+1):
            v = s & -s
            nbr[s] = nbr[s-v] | g[v]
            if not s & nbr[s]:
                alpha = max(alpha, s.bit_count())
                delta = max(delta, s.bit_count()-nbr[s].bit_count())
        seen = 1
        while nbr[seen] & ~seen:
            seen |= nbr[seen]
        return alpha, matching(full), delta, seen == full

    def evaluate(mask):
        g = adjacency(mask)

        @cache
        def play(s):
            if not any(g[a] & s for a in bits(s)):
                return s.bit_count()
            return max(play(s-a-b+c) for a in bits(s) for b in bits(g[a] & s)
                       for c in bits(g[b] & ~s))

        return play

    total = bridges = unstable = tight = 0
    graphs = range(1 << len(edges))
    if example is not None:
        graphs = [sum(1 << edges.index((1 << a, 1 << b)) for a, b in example)]
    for mask in graphs:
        alpha, nu, delta, connected = stats(mask)
        if not connected:
            continue
        play = evaluate(mask)
        for e in bits(mask):
            a, m, d, joined = stats(mask-e)
            if d != delta+2:
                continue
            assert (a, m) == (alpha+1, nu-1)
            x, y = edges[e.bit_length()-1]
            u, t, c = n-2*nu, n-alpha-nu, 2*nu-n+alpha
            r = u-delta
            bound = alpha+u-3*t-1 - ((c+r-1)//12 if r else 0)
            scores = play(full-x), play(full-y), play(full-x-y)
            value = sum(scores)-max(scores)
            assert value >= bound
            total += 1
            bridges += not joined
            unstable += r > 0
            tight += value == bound
    print(n, total, bridges, unstable, tight)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for size in range(2, 7):
        check(size)
    check(13, [(0, 1), (0, 3), (1, 3), (2, 3), (3, 4),
               (4, 5), (4, 6), (5, 6), (5, 7), (7, 8), (7, 9),
               (6, 10), (10, 11), (10, 12)])
