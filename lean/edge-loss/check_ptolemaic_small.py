"""Direct metric and game checks for Ptolemaic.md. No use of the level decomposition."""

from collections import Counter
from itertools import combinations
import sys

from check_rank_three_small import canonical, exact
from check_two_theta_small import load
from check_theta_products_small import possible, scores


FOUR = (("UL",), ("D", "UC"), ("UCD", "DUC"), ("D", "U", "UCL"))
FIVE = (("D", "UC"), ("UCD", "DUC"), ("U", "DL", "UC"),
        ("D", "D", "UCUC"), ("D", "D", "U", "UCC"))


def metric(n, edges):
    d = [[n]*n for _ in range(n)]
    for i in range(n):
        d[i][i] = 0
    for u, v in edges:
        d[u][v] = d[v][u] = 1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j] = min(d[i][j], d[i][k]+d[k][j])
    assert max(map(max, d)) < n
    for a, b, c, e in combinations(range(n), 4):
        p = d[a][b]*d[c][e], d[a][c]*d[b][e], d[a][e]*d[b][c]
        if 2*max(p) > sum(p):
            return False
    return True


def graphs(limit):
    previous = {0: []}
    for n in range(2, limit+1):
        current = {}
        for edges in previous.values():
            for mask in range(1, 1 << (n-1)):
                more = edges + [(v, n-1) for v in range(n-1) if mask >> v & 1]
                if metric(n, more):
                    current[canonical(n, more)] = more
        for edges in current.values():
            yield n, edges
        previous = current


def margin(fields, patterns):
    return max(sum(fields[j] for j in term) for words in patterns for term in scores(words))


def check(lines):
    table = load(lines)
    assert not any(line.strip() for line in lines)
    assert all(possible(words) for words in FOUR+FIVE)
    counts = Counter()
    roots = weak = 0
    for n, edges in graphs(8):
        counts[n] += 1
        for t, fields in exact(n, edges):
            roots += 1
            table(t, fields)
            assert margin(fields, FIVE) > 0
            m = margin(fields, FOUR)
            assert m >= 0
            weak += m == 0
    print("graphs", sorted(counts.items()), "roots", roots, "fields", roots*40)
    print("exact weak zeros", weak)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check(iter(sys.stdin))
