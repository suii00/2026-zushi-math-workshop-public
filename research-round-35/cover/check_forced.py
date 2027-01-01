"""Forced.md. Check the graph alternative and the strict bound from legal jumps."""

from functools import cache
from itertools import combinations
from check_component_small import extend


def check(n, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    full = frozenset(range(n))
    independent = {}
    for k in range(n + 1):
        for choice in combinations(full, k):
            s = frozenset(choice)
            near = set().union(*(adj[i] for i in s))
            if not near & s:
                independent[s] = k - len(near)
    gap = max(independent.values())
    t = frozenset.intersection(*(s for s, d in independent.items() if d == gap))
    boundary = set().union(*(adj[i] for i in t))
    alpha = max(map(len, independent))
    core = frozenset.intersection(*(s for s in independent if len(s) == alpha))

    @cache
    def assign(left, right):
        # A bijection that sends each vertex to a neighbor.
        if not left:
            return True
        v = min(left)
        return any(assign(left - {v}, right - {w}) for w in right & adj[v])

    perfect = assign(full, full)
    assert perfect == (gap == 0)
    forced = choices = 0
    if perfect:
        for v in full:
            if not any(assign(full - {v, w}, full - {v, w}) for w in adj[v]):
                assert v not in core
                for w in adj[v]:
                    assert any(len(s) == alpha and s.isdisjoint((v, w))
                               for s in independent)
                    choices += 1
                forced += 1

    @cache
    def finish(s):
        if s in independent:
            return len(s)
        return max(finish((s - {a, b}) | {c}) for b in s
                   for a in adj[b] & s for c in adj[b] - s)

    @cache
    def refill(x, s):
        # Exactly one C, with any number of O before and after.
        best = finish(s | {x}) if x not in s else -1
        for b in s:
            for a in adj[b] & s:
                for c in adj[b] - s:
                    best = max(best, refill(x, (s - {a, b}) | {c}))
        return best

    outside = full - t - boundary
    checked = 0
    if outside:
        for x in t | boundary:
            f = finish(full - {x})
            m = max(finish(full - {x, y}) for y in adj[x])
            r = max(refill(x, full - {x, y}) for y in adj[x])
            assert f + min(m, r) >= 2 * alpha - (n - alpha)
            checked += 1
    return perfect, forced, choices, checked


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    graphs = [[]]
    for n in range(2, 9):
        graphs = extend(n, graphs)
        print(n, len(graphs), *map(sum, zip(*(check(n, e) for e in graphs))))
