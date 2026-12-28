"""Minimise ordinary jumps on every small labelled conflict configuration."""
from collections import Counter
from itertools import combinations, permutations


def analyse(n, edges):
    neighbours = [set() for _ in range(n)]
    for i, j in edges:
        neighbours[i].add(j)
        neighbours[j].add(i)
    triples = [(1 << i | 1 << j, 1 << k)
               for j in range(n) for i, k in permutations(neighbours[j], 2)]
    pairs = [(1 << i | 1 << j, i, j) for i, j in edges]
    dist = {}
    for pop in range(n+1):
        for mask in range(1 << n):
            if mask.bit_count() != pop:
                continue
            conflicts = [(i, j) for p, i, j in pairs if mask & p == p]
            if not (mask & 1 or conflicts):
                dist[mask] = 0
            else:
                dist[mask] = min((1+dist[mask ^ ab ^ c] for ab, c in triples
                                  if mask & (ab | c) == ab), default=n+1)
            if conflicts and not mask & 1:
                yield neighbours, conflicts, dist[mask]


def run():
    counts = Counter()
    for n in range(3, 7):
        for size in range(1, n):
            # Relabel the distinguished point as 0 and its selected
            # neighbours as 1,...,size. Other edges are unrestricted.
            z = set(range(1, size+1))
            a = set(range(size+1, n))
            chosen = [(0, i) for i in z]
            rest = [e for e in combinations(range(n), 2) if e not in chosen]
            for mask in range(1 << len(rest)):
                edges = chosen + [e for i, e in enumerate(rest) if mask >> i & 1]
                for adj, conflicts, d in analyse(n, edges):
                    if any(i not in z and j not in z for i, j in conflicts):
                        continue
                    if any(not (adj[i] & a) for e in conflicts for i in e if i in a):
                        continue
                    if any(i in z and j in z and len(adj[i]) == len(adj[j]) == 2
                           for i, j in conflicts):
                        continue
                    k = len({i for e in conflicts for i in e if i in z})
                    assert 3*d <= 4*k+2
                    counts[k, d] += 1
    print("nontrivial", counts.total(), sorted(counts.items()))
    # Removing either local condition may cost the vacancy at 0.
    for edges in [[(0, 1), (1, 2)], [(0, 1), (1, 2), (2, 0)]]:
        assert any(d > 3 for _, _, d in analyse(3, edges))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    run()
