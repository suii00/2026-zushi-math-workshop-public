"""Check interpolation for Parameter.md from directed cuts and matchings."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, prod


def times_linear(poly, root):
    result = [0] * (len(poly) + 1)
    for j, term in enumerate(poly):
        result[j + 1] += term
        result[j] -= term * root
    return result


def coefficient(points, k):
    answer = 0
    for x, y in points:
        poly = [1]
        den = 1
        for u, _ in points:
            if u != x:
                poly = times_linear(poly, u)
                den *= x - u
        answer += Q(y * poly[k], den)
    return answer


def recurrence(h, k):
    poly = [1]
    for j in range(h + 1):
        for _ in range(h * (k - 1) + 1):
            poly = times_linear(poly, 1 << j)
    return poly


def extrapolate(poly, values, start):
    assert len(values) + 1 == len(poly)
    for _ in range(start):
        x = -sum(a * b for a, b in zip(poly[1:], values, strict=True))
        assert x % poly[0] == 0
        values = [x // poly[0]] + values[:-1]
    return values[0]


def cuts(n, edges, k):
    result = []
    for s in range(1, 1 << n):
        incoming = sum(1 for u, v in edges if s >> v & 1 and not s >> u & 1)
        if incoming < k:
            result.append((s, k - incoming))
    return result


def circle(n, k):
    return [(i, (i + j) % n) for i in range(n) for j in range(1, k + 1)]


def raw():
    for n in range(3, 13):
        for k in range(1, (n + 1) // 2):
            assert cuts(n, circle(n, k), k) == [((1 << n) - 1, k)]
    for k in (1, 2):
        # One P, one Z and one R. Actual directed graph.
        m = 2 * k + 1
        n = 4 * m
        arcs = [(i + t, j + t) for t in range(0, n, m) for i, j in circle(m, k)]
        arcs += [(m, 2*m), (2*m, 3*m), (3*m, 0)]
        arcs += [(i, t) for t in range(m, n, m) for i in range(1, k + 1)]
        assert len(set(arcs + [(v, u) for u, v in arcs])) == 2 * len(arcs)
        constraints = cuts(n, arcs, k)
        assert all(s & 1 and s % (1 << m) == (1 << m) - 1 for s, _ in constraints)
        values = [0] * (n + 1)
        for a in range(1 << n):
            if all((a & s).bit_count() >= b for s, b in constraints):
                values[a.bit_count()] += 1
        groups = table([(0,)], 1, k)
        assert (sum(values), values[k]) == query(groups, m, m, k)
        print("raw", n, k, sum(values), values[k])


def table(left, r, k):
    # Contracted cuts with the sink (index 0); count each group up to k.
    ell = len(left)
    h = 1 + ell + r
    edges = [(h + i, 1 + i) for i in range(ell)]
    edges += [(1 + i, 1 + ell + j) for i, row in enumerate(left) for j in row]
    edges += [(1 + ell + j, 0) for j in range(r)]
    conditions = [(tuple(i for i in range(h + ell) if s >> i & 1), b)
                  for s, b in cuts(h + ell, edges, k) if s & 1]
    hist = {}
    for a in product(range(k + 1), repeat=h + ell):
        if all(sum(a[i] for i in sel) >= b for sel, b in conditions):
            key = tuple(sorted(a[:h])), tuple(sorted(a[h:]))
            hist[key] = hist.get(key, 0) + 1
    return hist


def query(hist, m, p, k):
    def weights(n):
        w = [comb(n, i) for i in range(k)]
        return w + [(1 << n) - sum(w)]

    wm, wp = weights(m), weights(p)
    total = fixed = 0
    for (a, b), mult in hist.items():
        total += mult * prod(wm[i] for i in a) * prod(wp[i] for i in b)
        if sum(a) + sum(b) == k:
            fixed += mult * prod(comb(m, i) for i in a) * prod(comb(p, i) for i in b)
    return total, fixed


def matchable(left, r, k):
    return sum(any(all(j in left[i] for i, j in zip(sub, perm, strict=True))
                   for perm in permutations(range(r), k))
               for sub in combinations(range(len(left)), k))


def recover(left, r, k):
    h = 1 + len(left) + r
    poly = recurrence(h, k)
    hist = table(left, r, k)
    base = 2 * k + 1
    start = base + len(left) + sum(map(len, left)) + r + k * (2 * len(left) + r)
    total, fixed = [], []
    for p in range(base, base + len(left) + 1):
        values = [query(hist, m, p, k)[0] for m in range(start, start + len(poly) - 1)]
        total.append(((1 << p) - 1, extrapolate(poly, values, start)))
        if p <= base + k:
            fixed.append((p, query(hist, start, p, k)[1]))
    assert coefficient(total, k) == coefficient(fixed, k) == matchable(left, r, k)


def bipartite():
    count = 0
    for ell, r in [(1, 1), (2, 2), (3, 2), (2, 3)]:
        rows = [set(j for j in range(r) if b >> j & 1) for b in range(1, 1 << r)]
        for left in product(rows, repeat=ell):
            if len(set.union(*left)) == r:
                for k in range(1, min(ell, r) + 1):
                    recover(left, r, k)
                    count += 1
    print("bipartite", count)


def undirected():
    count = 0
    for n in range(2, 5):
        all_edges = list(combinations(range(n), 2))
        for mask in range(1 << len(all_edges)):
            edges = [e for j, e in enumerate(all_edges) if mask >> j & 1]
            for a in range(1, n // 2 + 1):
                k = 2 * a
                direct = sum(len(set().union(*part)) == k for part in combinations(edges, a))
                points = [(Q(r-1, 2*r), Q(matchable(edges * r, n, k), r**k))
                          for r in range(1, a + 2)]
                assert coefficient(points, a) == direct
                count += 1
    print("undirected", count)


def even_degree():
    checked = forced = 0
    for n in range(1, 5):
        arcs = list(permutations(range(n), 2))
        for mask in range(1 << len(arcs)):
            edges = [e for i, e in enumerate(arcs) if mask >> i & 1]
            din = [sum(v == i for _, v in edges) for i in range(n)]
            dout = [sum(u == i for u, _ in edges) for i in range(n)]
            for k in range(1, n + 1):
                if max(a + b for a, b in zip(din, dout, strict=True)) > 2 * k:
                    continue
                if min(din) < k - 1:
                    continue
                checked += 1
                force = sum(1 << i for i in range(n) if din[i] < k)
                forced += int(force != 0)
                f = {}
                for s in range(1, 1 << n):
                    cross = sum((s >> u ^ s >> v) & 1 for u, v in edges)
                    w = sum(din[i] - dout[i] + 2 * (force >> i & 1)
                            for i in range(n) if s >> i & 1)
                    assert w >= 0
                    f[s] = (cross + w) // 2
                extreme = [s for s in f if all(f[t] > f[s] for t in f if t != s and t & s == t)]
                assert all(a & b in (0, a, b) for a in extreme for b in extreme)
                req = cuts(n, edges, k)
                for a in range(1 << n):
                    yes = all((s & a).bit_count() >= b for s, b in req)
                    alt = a & force == force and all(
                        f[s] + (s & a & ~force).bit_count() >= k for s in extreme)
                    assert yes == alt
    print("degree", checked, forced)


if __name__ == "__main__":
    raw()
    bipartite()
    undirected()
    even_degree()
