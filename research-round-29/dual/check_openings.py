"""Directed-edge guarantees for the one-hole and two-hole games. Python 3.12."""

from functools import cache
from itertools import permutations
import sys

from check_free import code, unrooted, verify_rules


def solve(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    triples = [(1 << a | 1 << b, 1 << c)
               for b in range(n) for a, c in permutations(adj[b], 2)]
    full = (1 << n) - 1
    alpha = max(s.bit_count() for s in range(full+1)
                if all(not (s >> a & s >> b & 1) for a, b in edges))

    @cache
    def best(s):
        return max((best(s ^ x ^ y) for x, y in triples
                    if s & x == x and not s & y), default=s.bit_count())

    single = [best(full ^ 1 << i) for i in range(n)]
    double = {(i, j): best(full ^ 1 << i ^ 1 << j)
              for i in range(n) for j in adj[i]}
    pair = [max(double[i, j] for j in adj[i]) for i in range(n)]
    return alpha, single, double, pair


def score(n, a, x, y, z):
    return 6*n - 5*(6*a-max(6*y, 4*x+2*y, 3*x+3*z))


def main():
    verify_rules(sys.argv[1])
    trees = tests = fixed = paired = 0
    for n in range(2, 13):
        for t in unrooted(n):
            trees += 1
            ids = [ord(c) - ord("a") for c in code(t)]
            edges = list(zip(ids[::2], ids[1::2]))
            a, f, g, u = solve(n, edges)
            bad = [5*(a-k) > n for k in f]
            for i in range(n):
                assert sum(bad[j] for j in range(n) if (i, j) in g) <= 1 or not bad[i]
            for (i, j), value in g.items():
                tests += 1
                assert score(n, a, f[i], u[i], f[j]) >= 0
                if score(n, a, f[i], value, f[j]) < 0:
                    fixed += 1
                if bad[i] and bad[j]:
                    paired += 1
                    assert 5*(a-value) <= n
    print("trees", trees, "ordered", tests, "fixed fails", fixed, "bad pairs", paired)

    for n, edges, j, expected in [
        (9, [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5), (5, 6), (2, 7), (7, 8)],
         1, (5, 3, 4, 3, 4)),
        (12, [(0, 1), (1, 2), (2, 3), (3, 4), (3, 5), (0, 6)]
         + [(i, i+1) for i in range(6, 11)], 6, (7, 4, 5, 5, 4)),
        (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 1, (2, 1, 1, 1, 1)),
    ]:
        a, f, g, u = solve(n, edges)
        row = a, f[0], u[0], f[j], g[0, j]
        assert row == expected
        print(n, *row)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("python3.12 -B check_openings.py TABLES")
    main()
