"""Recheck the two constructions on all connected rooted boards through order six."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations

from check_cactus_apex_small import direct


def components(adj, vertices):
    rest = set(vertices)
    while rest:
        todo = [rest.pop()]
        for i in todo:
            for j in adj[i] & rest:
                todo.append(j)
                rest.remove(j)
        yield frozenset(todo)


def fixed(adj, vertices, holes):
    moves = [(1 << a | 1 << b, 1 << c) for b in vertices
             for a, c in permutations(adj[b] & vertices, 2)]

    @cache
    def search(p):
        return max((search(p ^ u ^ v) for u, v in moves if p & (u | v) == u),
                   default=p.bit_count())

    full = sum(1 << v for v in vertices)
    return [search(full ^ (1 << h)) for h in holes]


def inspect(n, edges, stats):
    vertices = set(range(n))
    adj = [set() for _ in range(n+1)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    if len(list(components(adj, vertices))) != 1:
        return
    stats["graphs"] += 1
    for x in range(n):
        def swap(j):
            return 0 if j == x else x if j == 0 else j

        alpha, m, t = direct(n, [tuple(sorted((swap(i), swap(j)))) for i, j in edges])
        d = m+alpha-n
        if t:
            stats["mandatory"] += 1
        else:
            stats["optional"] += 1
            adj[n].add(x)
            adj[x].add(n)
            f, = fixed(adj, vertices | {n}, [n])
            adj[x].remove(n)
            adj[n].remove(x)
            assert 3*f >= alpha+1 and m <= n-f
        # The same opening works without a forced root. A component
        # of order one is left untouched. If all are singletons, use D.
        cost = kept = a_sum = remainder = 0
        nontrivial = False
        for comp in components(adj, vertices-{x}):
            if len(comp) == 1:
                assert not t
                kept += 1
                a_sum += 1
                continue
            nontrivial = True
            a = max(len(s) for k in range(len(comp)+1) for s in combinations(comp, k)
                    if all(j not in adj[i] for i, j in combinations(s, 2)))
            a_sum += a
            remainder += (2*a)//3
            f = fixed(adj, comp, adj[x] & comp)
            assert 3*min(f) >= a
            cost += len(comp)-max(f)
            kept += max(f)
        assert alpha == t+a_sum
        if nontrivial:
            assert m <= cost == n-1-kept and 3*d+3 <= 2*alpha+t
            assert d <= remainder+t-1
            stats["opening", t] += 1
        else:
            assert d == 0
        assert n == 1 or 3*d+2 <= n
        assert 3*d+1+t <= 2*alpha
        assert 3*d <= 2*(n-alpha) and 3*d+1 <= n
        if 3*d+1 == n:
            assert alpha == (n+1)//2 and (n % 6 == 1 or (n % 6 == 4 and not t))
            stats["tight", n] += 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    counts = Counter()
    for order in range(1, 7):
        all_edges = list(combinations(range(order), 2))
        for mask in range(1 << len(all_edges)):
            inspect(order, [e for k, e in enumerate(all_edges) if mask >> k & 1], counts)
    print(dict(counts))
