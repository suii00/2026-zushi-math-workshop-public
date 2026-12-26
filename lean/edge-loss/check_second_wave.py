"""Exact checks for the even-p correction and the second set of limits."""
from fractions import Fraction
from itertools import combinations
from math import comb
from check_marked_shift import missing, terms, vertices


def internal(p):
    """Keep the entrance u fixed. Compare unlabelled graphs, not marked edges."""
    n = p+3
    u = n-1
    tree = {(i, i+1) for i in range(4)} | {(2, 5)} | {(i, i+1) for i in range(5, u)}
    occupied = {0, 2, 4} | set(range(6, n, 2))
    assert u in occupied and len(occupied) == p//2+2

    def canonical(edges, mark=()):
        # Distinguish the two endpoints of a removed edge as an unordered set.
        adj = [[] for _ in range(n)]
        for x, y in edges:
            adj[x].append(y)
            adj[y].append(x)
        seen = set()

        def walk(x):
            seen.add(x)
            return int(x in mark), tuple(sorted(walk(y) for y in adj[x] if y not in seen))

        code = walk(u)
        return code if len(seen) == n else None

    orig = canonical(tree)
    shapes = set()
    marked = labelled = doubled = 0
    for edge in combinations(range(n), 2):
        if edge in tree or occupied.issuperset(edge):
            continue
        graph = tree | {edge}
        old = [f for f in graph if canonical(graph-{f}) == orig]
        assert len(old) in (1, 2)
        if len(old) == 2:
            doubled += 1
        # Every spanning tree of a connected unicyclic graph removes one edge.
        # Rejoin its two marked ends to recover the graph up to isomorphism.
        shapes.add(min(code for f in graph if (code := canonical(graph-{f}, f))))
        marked += 1
        labelled += Fraction(1, len(old))
    assert doubled == 2 and marked == 3*p*(p+2)//8
    assert len(shapes) == 3*p*(p-2)//8+2
    assert labelled == 3*p*(p+2)//8-1
    print("p", p, "eligible", marked, "unlabelled", len(shapes), "labelled", labelled)


def test(m):
    """All edge-bit assignments, one fixed C of each possible size."""
    edge = list(combinations(range(m), 2))
    freq = [0]*(m+1)
    data = {(c, w): [0]*4 for w in range(1, m+1) for c in range(m-w+1)}
    for g in range(1 << len(edge)):
        bad = [(1 << edge[i][0]) | (1 << edge[i][1]) for i in vertices(g)]
        allowed = [s for s in range(1 << m) if all(s & e != e for e in bad)]
        w = max(map(int.bit_count, allowed))
        freq[w] += 1
        top = [s for s in allowed if s.bit_count() == w]
        for c in range(m-w+1):
            sets = [s for s in top if s % (1 << c) == 0]
            if not sets:
                continue
            row = data[c, w]
            core = (1 << m)-1
            for s in sets:
                core &= s
            row[0] += 1
            row[1] += int(len(sets) == 1)
            row[2] += core.bit_count()
            row[3] += sum(any(s >> i & 1 == 0 for s in sets) for i in range(c, m))
    positive = 0
    for (c, w), (n, one, total, keep) in data.items():
        k = m-c
        count = comb(k, w)
        prob = Fraction(1, 1 << missing(w))
        delta = terms(m, c, w)[4]
        more = sum(Fraction(comb(w, i)*comb(k-w, w-i),
                            1 << (missing(w)-missing(i))) for i in range(2, w))
        cap = sum(Fraction(i*comb(w, i)*comb(k-w, w-i),
                           1 << (missing(w)-missing(i))) for i in range(1, w))
        low = max(0, 1-delta-more)*prob
        a0 = sum(freq[:w+1])
        assert 1-(1-low)**count <= Fraction(n, a0) <= 1-(1-prob)**count
        assert count*(1-prob)**(count-1)*low <= Fraction(one, a0)
        assert Fraction(one, a0) <= count*(1-low)**(count-1)*prob
        assert 0 <= Fraction(total-w*one, a0) <= count*prob*cap
        assert Fraction(total, a0) <= k*(1-low)**comb(k-1, w)
        assert keep == n*k-total
        positive += total > w*one
    print("M", m, "groups", len(data), "nonunique with common points", positive)


def crossing(j):
    """Solve mu >= 1 exactly by bisection at c = F_j-M+w+2."""
    a, b = 0, 1
    for _ in range(j):
        a, b = b, a+b
    n0 = (5*a+3)//6
    x = n0.bit_length()

    def available(n, w):
        return 2*(n-j-3)-a-w-2

    # Pick the closest crossing on a multiplicative scale.
    w = 1
    while comb(available(n0, w+1), w+1) >= 1 << missing(w+1):
        w += 1
    if (comb(available(n0, w), w)*comb(available(n0, w+1), w+1)
            > 1 << (missing(w)+missing(w+1))):
        w += 1
    scale = 1 << missing(w)
    lo, hi = (a+w+2)//2+j+4, a
    while lo+1 < hi:
        n = (lo+hi)//2
        if comb(available(n, w), w) < scale:
            lo = n
        else:
            hi = n
    m = hi-j-3
    c = a-m+w+2
    prev = comb(available(lo, w), w)
    curr = comb(available(hi, w), w)
    assert prev < scale <= curr
    assert 2 <= c and 4*c <= m and w <= 10*x
    lam0 = Fraction(comb(m, w), scale)
    lam1 = Fraction(comb(m, w+1), 1 << missing(w+1))
    print("j", j, "w", w, "n/F", format(float(Fraction(hi, a)), ".8f"),
          "mu-1", format(float(Fraction(curr-scale, scale)), ".4g"),
          "lambda", format(float(lam0), ".4g"), format(float(lam1), ".4g"))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    for j in (8, 10, 12, 16, 20):
        internal(j)
    for m in (3, 4, 5, 6):
        test(m)
    for j in (34, 116, 138, 192):
        crossing(j)
