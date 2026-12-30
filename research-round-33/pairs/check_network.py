"""Small standalone checks of Network.md. Vertices of J are numbered from zero."""
from functools import cache
from itertools import combinations


def points(a):
    while a:
        v = a & -a
        yield v.bit_length()-1
        a -= v


def parts(adj, left):
    while left:
        mask = left & -left
        todo = mask
        while todo:
            i = (todo & -todo).bit_length()-1
            todo ^= 1 << i
            add = adj[i] & left & ~mask
            mask |= add
            todo |= add
        yield mask
        left ^= mask


def matching(adj):
    @cache
    def rec(s):
        if not s:
            return 0
        i = s.bit_length()-1
        r = s ^ (1 << i)
        return max([rec(r)]+[1+rec(r ^ (1 << j)) for j in points(r & adj[i])])
    return rec


def check(n, pairs):
    full = (1 << n)-1
    g = [0]*n
    for i, j in pairs:
        g[i] |= 1 << j
        g[j] |= 1 << i
    hsets = [h for h in range(full+1) if all((h >> i | h >> j) & 1 for i, j in pairs)]
    cuts = [tuple(parts(g, full ^ u)) for u in range(full+1)]
    # Take induced subgraphs of a single graph with three copies per point.
    expanded = [sum(1 << j for j in range(3*n)
                    if i != j and (i//3 == j//3 or (g[i//3] >> (j//3)) & 1))
                for i in range(3*n)]
    nu = matching(expanded)

    @cache
    def purchase(d):
        if not any(d):
            return 0
        i = next(i for i, a in enumerate(d) if a)
        r = list(d)
        r[i] -= 1
        val = 1 + purchase(tuple(r))
        for j in points(g[i]):
            if r[j]:
                r[j] -= 1
                val = min(val, 1 + purchase(tuple(r)))
                r[j] += 1
        return val

    best = n
    for h in hsets:
        w = max(sum(((c & h).bit_count()+1)//2 for c in cc)-u.bit_count()
                for u, cc in enumerate(cuts))
        mask = sum((3 + 4*((h >> i) & 1)) << (3*i) for i in range(n))
        assert w == n + h.bit_count() - nu(mask)
        price = min(purchase(tuple(((h >> i) & 1)+2*((b >> i) & 1)
                                   for i in range(n)))-b.bit_count() for b in range(full+1))
        assert price == w
        best = min(best, w)
    lower = sum((min((h & c).bit_count() for h in hsets)+1)//2 for c in cuts[0])
    assert lower <= best <= n//2
    if max(map(int.bit_count, g)) <= 3:
        assert lower == best
    return len(hsets), best, lower


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        times = 0
        for s in range(1 << len(edges)):
            times += check(n, [edges[j] for j in points(s)])[0]
        print("labelled", n, 1 << len(edges), times)
    print("cycle", check(7, [(j, (j+1) % 7) for j in range(7)]))
