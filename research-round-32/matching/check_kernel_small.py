"""Directly test U and UCL for all roots through six vertices."""

from functools import cache
from itertools import combinations

from check_prescribed_small import bits


def inspect(n, edges):
    allv = (1 << n)-1
    g = {v: 0 for v in bits(allv)}
    for a, b in edges:
        g[a] |= b
        g[b] |= a

    nbr = [0] * (allv+1)
    for s in range(1, allv+1):
        v = s & -s
        nbr[s] = nbr[s-v] | g[v]
    reached = 1
    while nbr[reached] & ~reached:
        reached |= nbr[reached]
    if reached != allv:
        return (0,)*4

    independent = [s for s in range(allv+1) if not s & nbr[s]]
    alpha = max(s.bit_count() for s in independent)
    deficiency = max(s.bit_count()-nbr[s].bit_count() for s in independent)
    kernel = core = allv
    for s in independent:
        if s.bit_count()-nbr[s].bit_count() == deficiency:
            kernel &= s
        if s.bit_count() == alpha:
            core &= s

    @cache
    def matching(s):
        if s == 0:
            return 0
        a = s & -s
        return max([matching(s-a)] + [1+matching(s-a-b) for b in bits(g[a] & s)])

    @cache
    def play(s):
        if not s & nbr[s]:
            return s.bit_count()
        return max(play(s-a-b+c) for a in bits(s) for b in bits(g[a] & s)
                   for c in bits(g[b] & ~s))

    tau = n-alpha
    nu = matching(allv)
    base = 4*tau-nu
    extra = improved = 0
    for v in bits(allv):
        single = n+1-play(allv-v)
        double = n-1-max(play(allv-v-u) for u in bits(g[v]))
        exception = bool(v & kernel) and g[v].bit_count() == 1
        assert 2*min(single, double) <= base+exception
        if (v & kernel and not exception) or v & nbr[kernel]:
            assert 2*double <= base
        extra += exception
        improved += (tau == nu and tau % 2 == 1 and bool(v & core) and not exception)
    return 1, n, extra, improved


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for n in range(2, 7):
        edges = list(combinations(bits((1 << n)-1), 2))
        counts = (inspect(n, (edges[e.bit_length()-1] for e in bits(mask)))
                  for mask in range(1 << len(edges)))
        print(n, *map(sum, zip(*counts)))
