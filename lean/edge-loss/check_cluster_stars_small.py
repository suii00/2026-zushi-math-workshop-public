"""Small independent comparisons for ClusterStars.md. No profile calculus."""
from functools import cache
from itertools import combinations, permutations

from check_unicyclic_small import solve_component


def examples():
    # The square with a pendant root.
    e = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 1)]
    assert solve_component(5, e)[:3] == (3, 3, 1)
    print("square", [solve_component(5, e, x)[2] for x in range(5)])

    # Two K_{2,3} with a two-vertex link between the smaller sides.
    e = [(i + o, j + o) for o in (0, 5) for i in range(2) for j in range(2, 5)]
    e += [(0, 10), (10, 11), (11, 5)]
    ds = []
    for x in range(12):
        a, _, d = solve_component(12, e, x)[:3]
        assert a == 7 and 5*d <= 12 - (2 if x in (0, 1, 5, 6) else 1)
        ds.append(d)
    print("linked", ds)


def parts(n, low=1):
    if not n:
        yield ()
    for i in range(low, n + 1):
        for u in parts(n - i, i):
            yield (i,) + u


def fan(rows):
    # Vertex 0 is the center. Omitted edges are all within the rows.
    n = sum(rows) + 1
    edges = [(0, i) for i in range(1, n)]
    first = 1
    for q in rows:
        edges.extend(combinations(range(first, first + q), 2))
        first += q
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    jumps = [((1 << u) | (1 << v), 1 << w)
             for v in range(n) for u, w in permutations(adj[v], 2)]
    masks = [(1 << u) | (1 << v) for u, v in edges]

    @cache
    def best(s):
        if all(s & m != m for m in masks):
            return s.bit_count()
        return max(best(s ^ a ^ b) for a, b in jumps if s & a == a and not s & b)

    worst = max(s.bit_count() - best(s) for s in range(0, 1 << n, 2))
    return worst, sum(rows) - len(rows)


def fans():
    checked = 0
    for k in range(1, 11):
        for rows in parts(k):
            if len(rows) == 1 or max(rows) >= 3 or rows.count(2) % 2 == 0:
                used, allowed = fan(rows)
                assert used <= allowed, rows
                checked += 1
    assert fan((1, 2)) == (2, 1)
    print("fans", checked, "excluded (1,2)", fan((1, 2)))


if __name__ == "__main__":
    examples()
    fans()
