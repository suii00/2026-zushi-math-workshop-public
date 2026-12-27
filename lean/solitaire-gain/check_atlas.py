"""Compare Harish v1.0.0 (10.5281/zenodo.21285776) with the short paper.

Usage: python3.12 -B check_atlas.py /path/to/archive.zip
Read data only. Do not extract or execute any part of the archive.
"""

from collections import Counter
import csv
from functools import cache
from hashlib import sha256
from io import TextIOWrapper
import json
from math import comb, gcd
from pathlib import Path
import sys
from zipfile import ZipFile

from check_example import jumps, successors

DIGEST = "3561659d9e6c9431a1c689f68d2bf351b51596ce2a28c9c717fc5161b634dc43"


def rows(z, name):
    member, = [f for f in z.namelist() if f.endswith("/data/" + name)]
    with z.open(member) as raw, TextIOWrapper(raw, encoding="utf-8") as stream:
        yield from csv.DictReader(stream)


def graph(row):
    n = int(row["n"])
    edges = [tuple(map(int, pair.split("-"))) for pair in row["edges"].split()]
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v and v not in neighbors[u]
        neighbors[u].add(v)
        neighbors[v].add(u)
    seen = {0}
    pending = [0]
    while pending:
        for u in neighbors[pending.pop()] - seen:
            pending.append(u)
            seen.add(u)
    assert len(seen) == n
    maxima = list(map(int, row["per_hole_max"].split()))
    assert len(maxima) == n and int(row["fs"]) == max(maxima)
    if n <= 9:
        assert compute(n, edges)[0] == maxima
    return neighbors


def rooted(adj, u, parent):
    return tuple(sorted(rooted(adj, v, u) for v in adj[u] if v != parent))


def tree_key(adj):
    """Peel layers of leaves. Encode each rooted half at the centre(s)."""
    degree = list(map(len, adj))
    leaves = [v for v, d in enumerate(degree) if d == 1]
    remaining = len(adj)
    while remaining > 2:
        assert leaves
        remaining -= len(leaves)
        layer = []
        for u in leaves:
            degree[u] = 0
            for v in adj[u]:
                degree[v] -= 1
                if degree[v] == 1:
                    layer.append(v)
        leaves = layer
    assert len(leaves) == remaining

    if remaining == 1:
        return (rooted(adj, leaves[0], None),)
    a, b = leaves
    return tuple(sorted((rooted(adj, a, b), rooted(adj, b, a))))


def cycle_key(adj):
    # These CSV files put the cycle first, in traversal order.
    core = [s.copy() for s in adj]
    leaves = [v for v, s in enumerate(core) if len(s) == 1]
    while leaves:
        u = leaves.pop()
        v = core[u].pop()
        core[v].remove(u)
        if len(core[v]) == 1:
            leaves.append(v)
    k = sum(bool(s) for s in core)
    assert k >= 3
    assert all(core[i] == {(i-1) % k, (i+1) % k} for i in range(k))
    branches = tuple(tuple(sorted(rooted(adj, v, u) for v in adj[u] - core[u]))
                     for u in range(k))
    return min(t[i:] + t[:i] for t in (branches, branches[::-1]) for i in range(k))


@cache
def forests(size, limit):
    """Multisets of rooted trees of total size 'size', each of size <= limit."""
    if size == 0:
        return 1
    if limit == 0:
        return 0
    types = forests(limit - 1, limit - 1)
    return sum(comb(types + j - 1, j) * forests(size - j * limit, limit - 1)
               for j in range(size // limit + 1))


@cache
def fixed(n, orbits):
    if not orbits:
        return int(n == 0)
    d = orbits[0]
    return sum(forests(s - 1, s - 1) * fixed(n - d * s, orbits[1:])
               for s in range(1, n // d + 1))


def count_cycles(n, k):
    """Burnside count of decorations of a k-cycle by rooted trees."""
    total = 0
    for i in range(k):
        g = gcd(k, i)
        total += fixed(n, (k // g,) * g)
        f = sum((2*j - i) % k == 0 for j in range(k))
        total += fixed(n, (1,) * f + (2,) * ((k - f) // 2))
    assert total % (2*k) == 0
    return total // (2*k)


def compute(n, edges):
    paths = jumps(edges)

    @cache
    def best(board):
        return max((best(q) for q in successors(paths, board)), default=len(board))

    full = frozenset(range(n))
    maxima = [best(full - {h}) for h in range(n)]
    return maxima, best.cache_info().currsize


def verify_example(n, row, with_edge):
    # Label map from the paper to the atlas. In particular 56 maps to 01.
    p = [2, n-5, n-3, n-2, n-1, 0, 1, 3, n-4, *range(4, n-5)]
    assert sorted(p) == list(range(n))
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (1, 8)]
    edges.extend((0, x) for x in range(5, n) if x != 8)
    if with_edge:
        edges.append((5, 6))
    target = graph(row)
    assert len(target) == n and sum(map(len, target)) == 2 * len(edges)
    assert all(p[b] in target[p[a]] for a, b in edges)
    scores, states = compute(n, edges)
    maxima = list(map(int, row["per_hole_max"].split()))
    assert scores == [maxima[v] for v in p]
    assert states == int(row["states"])
    assert int(row["fs"]) == n - (5 if with_edge else 3)


def check(z):
    # The spanning table covers a subset of the unicyclic graphs. The tree
    # tables let us include every deletion even when the graph is unsolvable.
    spanning = rows(z, "spanning_results.csv")
    member, = [f for f in z.namelist() if f.endswith("/data/cycle_critical.json")]
    critical_table = iter(json.loads(z.read(member)))
    covered = skipped = solvable = critical = overlap = 0
    hits_by_length, boards_by_length = Counter(), Counter()
    totals = Counter()
    print("n trees unicyclic deletions max_gain plus_two_edges plus_two_graphs")
    family = []
    for n in range(4, 15):
        trees = {}
        for row in rows(z, f"results_{n}.csv"):
            adj = graph(row)
            assert len(adj) == n and sum(map(len, adj)) == 2 * (n - 1)
            key = tree_key(adj)
            assert key not in trees
            trees[key] = int(row["fs"]), int(row["ps"])
        distinct = set()
        boards = comparisons = hits = hit_boards = 0
        peak = -n
        for row in rows(z, f"uresults_{n}.csv"):
            adj = graph(row)
            assert len(adj) == n and sum(map(len, adj)) == 2 * n
            boards += 1
            hits_here = []
            is_solvable = int(row["ps"]) == 1
            solvable += is_solvable
            is_critical = is_solvable
            key = cycle_key(adj)
            assert key not in distinct
            distinct.add(key)
            k = len(key)
            edges = row["edges"].split()
            for a in range(k):
                b = (a + 1) % k
                assert edges[a] == f"{a}-{b}"
                adj[a].remove(b)
                adj[b].remove(a)
                value, minimum = trees[tree_key(adj)]
                is_critical &= minimum > 1
                delta = value - int(row["fs"])
                if is_solvable:
                    tree = next(spanning)
                    assert int(tree["id"]) == covered and int(tree["n"]) == n
                    assert tree["edges"].split() == edges[:a] + edges[a+1:]
                    assert int(tree["fs"]) == value
                    covered += 1
                    if n >= 9 and row["id"] == "14" and a == 0:
                        verify_example(n, row, True)
                        verify_example(n, tree, False)
                        family.append((n, row["id"], tree["id"], row["fs"], value))
                else:
                    skipped += delta == 2
                adj[a].add(b)
                adj[b].add(a)
                comparisons += 1
                peak = max(peak, delta)
                if delta == 2:
                    hits_here.append(edges[a])
            if is_critical:
                assert next(critical_table) == [n, k, row["edges"]]
                critical += 1
                overlap += bool(hits_here)
            if hits_here:
                if not hits_by_length[k]:
                    print("first hit", n, k, row["id"], row["edges"], hits_here, row["fs"])
                hits_by_length[k] += len(hits_here)
                boards_by_length[k] += 1
                hits += len(hits_here)
                hit_boards += 1
        assert Counter(map(len, distinct)) == {
            k: count_cycles(n, k) for k in range(3, n+1)}
        assert peak == (2 if n >= 9 else 1)
        print(n, len(trees), boards, comparisons, peak, hits, hit_boards)
        totals.update(trees=len(trees), boards=boards, comparisons=comparisons,
                      plus_two_edges=hits, plus_two_graphs=hit_boards)
    assert next(critical_table, None) is None
    print(dict(totals))
    print("length, graphs, edges", [(k, boards_by_length[k], hits_by_length[k])
                                    for k in sorted(hits_by_length)])
    print("solvable", solvable, "critical", critical, "overlap", overlap)
    assert next(spanning, None) is None
    assert [r[0] for r in family] == list(range(9, 15))
    print("spanning rows:", covered, "plus-two edges outside:", skipped)
    print("n G_id H_spanning_id F(G) F(H)")
    for pair in family:
        print(*pair)


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit(__doc__)
    archive = Path(sys.argv[1])
    if sha256(archive.read_bytes()).hexdigest() != DIGEST:
        raise SystemExit("Expected the original Zenodo v1.0.0 zip.")
    with ZipFile(archive) as z:
        check(z)
