"""Independent finite checks for the one-vertex extension of the tree bound.

Run python3.12 -B review/apex.py. Enumerate one tree per isomorphism
class and EVERY attachment subset of size >=2, without quotienting by
tree automorphisms. Count presentations, not unlabelled graphs.
"""
from functools import cache
from itertools import combinations
from tree_moves import tree_key, adjacent


def game(adj):
    """Return the score function with arbitrary initial pegs, on this board."""
    triples = []
    for v, nbrs in enumerate(adj):
        for a, b in combinations(nbrs, 2):
            mask = (1 << v) | (1 << a) | (1 << b)
            for end in (a, b):
                triples.append((mask, mask ^ (1 << end)))

    @cache
    def score(pegs):
        value = 0
        for mask, pre in triples:
            if pegs & mask == pre:
                value = max(value, score(pegs ^ mask))
        return value or pegs.bit_count()

    return score


def trial(n, edges):
    adj = adjacent(n, edges)
    full = (1 << n) - 1
    independent = [s for s in range(1 << n)
                   if all(not ((s >> a) & (s >> b) & 1) for a, b in edges)]
    alpha = max(s.bit_count() for s in independent)
    maxima = [s for s in independent if s.bit_count() == alpha]
    score = game(adj)
    single = [2 * score(full ^ (1 << i)) for i in range(n)]
    score.cache_clear()
    for v in range(n):
        # In T-v each nonleaf neighbor specifies one nontrivial component.
        t = sum(len(adj[y]) > 1 for y in adj[v])
        s = len(adj[v]) - t
        if single[v] < alpha:
            assert t == 1 and s > 0
        if single[v] == alpha and any(not (m >> v & 1) for m in maxima):
            assert (t == 1 and s > 0) or (
                n >= 4 and len(adj[v]) == 1 and len(adj[next(iter(adj[v]))]) == 2)
    count = hard = tight = 0
    for subset in range(1 << n):
        if subset.bit_count() < 2:
            continue
        ns = [x for x in range(n) if subset >> x & 1]
        # An independent set containing the new vertex may use exactly
        # the old independent sets disjoint from all its neighbors.
        target = max(alpha, 1 + max(s.bit_count() for s in independent if not s & subset))
        hard += max(single[x] for x in ns) < target
        extended = adjacent(n + 1, edges + [(n, x) for x in ns])
        best = game(extended)
        value = 2 * max(best((2 * full + 1) ^ (1 << v)) for v in range(n + 1))
        best.cache_clear()
        assert value >= target, (edges, ns, value, target)
        tight += value == target
        count += 1
    return count, hard, tight


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    trees = {"()": []}
    totals = [0, 0, 0]
    for n, expected in enumerate((1, 1, 2, 3, 6, 11, 23), 2):
        nxt = {}
        for edges in trees.values():
            for u in range(n - 1):
                new = edges + [(u, n - 1)]
                nxt[tree_key(adjacent(n, new))] = new
        trees = nxt
        assert len(trees) == expected
        rows = [trial(n, edges) for edges in trees.values()]
        counts = list(map(sum, zip(*rows)))
        assert counts[0] == expected * ((1 << n) - 1 - n)
        totals = list(map(sum, zip(totals, counts)))
        print("vertices", n + 1, "presentations, one-step failures, tight:", *counts)
    assert totals == [7448, 7, 1]
    print("total", *totals)
