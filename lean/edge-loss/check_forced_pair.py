"""Forced vertices at the last shortcut. Python 3.12, standard library."""
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations
from math import comb, erfc, exp, log, pi, sqrt


def subset(vertices):
    return sum(1 << v for v in vertices)


def largest(pool):
    w = max(map(int.bit_count, pool))
    return [s for s in pool if s.bit_count() == w]


def forced(m):
    """All graphs on m vertices. Use one fixed C per size by symmetry."""
    vertices = range(m)
    pairs = list(combinations(vertices, 2))
    groups = defaultdict(Counter)
    ordered = Counter()
    marked = cases = 0
    for mask in range(1 << len(pairs)):
        adj = [0] * m
        for j, (a, b) in enumerate(pairs):
            if mask & (1 << j):
                adj[a] |= 1 << b
                adj[b] |= 1 << a
        pool = [0]
        for v in vertices:
            pool += [state | (1 << v) for state in pool if not state & adj[v]]
        maxima = largest(pool)
        w = maxima[0].bit_count()
        for c in range(m+1):
            chosen = (1 << c) - 1
            avoiding = [s for s in maxima if not s & chosen]
            if not avoiding:
                continue
            core = (1 << m) - 1
            for s in avoiding:
                core &= s
            enlarged = pool + [s | (1 << m) for s in pool if not s & chosen]
            big = largest(enlarged)
            assert sorted(big) == sorted(s | (1 << m) for s in avoiding)
            for q in vertices:
                cases += 1
                neighbors = adj[q] | ((1 << m) if chosen & (1 << q) else 0)
                rest = largest([s for s in enlarged if not s & (1 << q)])
                mandatory = bool(core & (1 << q))
                assert rest[0].bit_count() == w+1-int(mandatory)
                disjoint = [s for s in rest if not s & neighbors]
                assert bool(disjoint) == mandatory
                if mandatory:
                    marked += 1
                    assert all(s & (1 << m) for s in disjoint)
                    assert sorted(s | (1 << q) for s in disjoint) == sorted(big)
                    d = neighbors.bit_count()
                    # Multiply by all possible choices of the original tip u
                    # and the set C. The two mark orders must have equal counts.
                    ordered[w, c, d] += (m+1) * comb(m, c)
                    if len(avoiding) == 1:
                        groups[c, avoiding[0], q][d] += 1
    for (w, c, d), count in ordered.items():
        assert count == ordered[w, d, c]
        if d == c:
            assert count % 2 == 0
    # TV distance of the conditional degree from Bin(m-w,1/2).
    # Compare with the overlap sum over all competitors containing q.
    strict = 0
    for (c, i, q), counts in groups.items():
        w = i.bit_count()
        delta = Fraction()
        for k in (w, w+1):
            for u in combinations(vertices, k):
                t = subset(u)
                if q not in u or (k == w and (t == i or t & ((1 << c)-1))):
                    continue
                loss = comb(k, 2) - comb((i & t).bit_count(), 2)
                delta += Fraction(1, 1 << loss)
        n = m-w
        tv = sum(abs(Fraction(counts[d], sum(counts.values()))
                     - Fraction(comb(n, d), 1 << n)) for d in range(n+1)) / 2
        assert tv <= delta
        strict += int(delta < 1)
    print('M', m, 'tests', cases, 'forced', marked, 'degree groups', len(groups),
          'bound below one', strict, 'degree pairs', len(ordered))


def windows(j):
    """Check the integer rounding and the two limits at shift zero."""
    f, g = 0, 1
    for _ in range(j):
        f, g = g, f+g
    with localcontext() as ctx:
        ctx.prec = 20 + j//4
        m0 = Decimal(2*f)/3
        a = (m0.ln()/Decimal(2).ln()).ln()
        v1 = -(2*a-a.ln()).sqrt()
        v2 = (3*m0.ln()-2*a).sqrt()
        values = []
        for v in (v1, v2):
            m = round(m0-v*m0.sqrt()/3)
            n = m+j+3
            assert g-f < n < f and j % 2 == 0
            z = float(Decimal(2*f-3*m)/Decimal(m).sqrt())
            x = log(n, 2)
            prob = .5*erfc(-z/sqrt(2))
            if z < 0:
                values.append(x*prob)
            else:
                values.append(exp(1.5*log(n)-z*z/2)/x/(2*sqrt(2*pi)*prob))
    print(j, *(f'{v:.7f}' for v in values))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    for order in (4, 5, 6):
        forced(order)
    for j in (60, 200, 800):
        windows(j)
    print('targets', f'{1/(2*sqrt(pi)):.7f}', f'{1/(2*sqrt(2*pi)):.7f}')
