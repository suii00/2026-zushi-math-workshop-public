"""Independent tests for TricyclicContact.md using exact finite boards."""
from collections import Counter
from itertools import combinations

from check_unicyclic_small import (
    attach_tree, enumerate_rooted_unicyclic, rooted_trees, solve_component,
)


def independent(size, edges):
    low = range(1 << size)
    bad = tuple((1 << a) | (1 << b) for a, b in edges)
    return [s for s in low if all((s & m) != m for m in bad)]


def examples():
    for n in range(2, 6):
        for tree in rooted_trees(n):
            edges = []
            assert attach_tree(tree, 0, 1, edges) == n
            yield n, edges
        if n >= 3:
            for size, _, _, edges in enumerate_rooted_unicyclic(n):
                assert n == size
                yield n, edges
    # Two triangles joined at one point, or joined by an edge.
    for n, offset in [(5, 2), (6, 3)]:
        triangles = [(j+i, j+(i+1) % 3) for j in (0, offset) for i in range(3)]
        edges = triangles + ([(2, 3)] if n == 6 else [])
        for v in (0, 2):
            yield n, [((i-v) % n, (j-v) % n) for i, j in edges]


def verify():
    counts = Counter()
    for n, edges in examples():
        s = independent(n, edges)
        alpha = max(z.bit_count() for z in s)
        avoid = max(z.bit_count() for z in s if not z & 1)
        for u, w in combinations(range(n), 2):
            both = (1 << u) | (1 << w)
            delta = int(any(z.bit_count() == alpha and not z & both for z in s))
            for qleaf in (0, 1):
                h = delta * (1-qleaf)
                q, p = n, n+1
                core = list(edges) + [(q, u), (q, w), (p, q), (p, 0)]
                if qleaf:
                    core.append((q, n+2))
                for stem in (0, 1):
                    for pleaf in (0, 1):
                        end = n+2+qleaf
                        graph = core + ([(p, end)] if pleaf else [])
                        size_g = end + pleaf
                        # Check the two formulas before adding the stem.
                        g = independent(size_g, graph)
                        a = max(z.bit_count() for z in g)
                        t = a - max(z.bit_count() for z in g if not (z >> p) & 1)
                        r = (1-pleaf)*(1-alpha+avoid)
                        assert a == qleaf + pleaf + alpha + max(h, r)
                        assert t == r * (1-h)
                        root = p
                        if stem:
                            root = size_g
                            graph.append((p, root))
                            size_g += 1
                        d = solve_component(size_g, graph, root)[2]
                        assert 5*d <= size_g
                        counts[h, stem] += 1
                        if h:
                            expanded = graph + [(p, i) for i in range(1, n)]
                            assert 5*solve_component(size_g, expanded, root)[2] <= size_g
    print("tests by (h, stem)", sorted(counts.items()))


if __name__ == "__main__":
    verify()
