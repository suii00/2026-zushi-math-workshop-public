"""Check the six-site classification and genuine gap-three examples directly."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations


def edges(pairs):
    return {tuple(sorted(e)) for e in pairs}


def classify():
    vertices = set(range(6))
    fixed = {(0, 1), (2, 3), (4, 5)}
    optional = sorted(set(combinations(range(6), 2))-fixed)
    paths, forks = set(), set()
    for v in permutations(range(6)):
        paths.add(frozenset(edges(zip(v, v[1:]))))
        y, x, r, s, u, w = v
        required = frozenset(edges([(y, x), (r, s), (u, w), (x, r), (u, r)]))
        forbidden = frozenset(edges(combinations((y, s, w), 2)))
        forks.add((required, forbidden))
    counts = Counter()
    for m in range(1 << len(optional)):
        graph = fixed | {e for i, e in enumerate(optional) if m >> i & 1}
        reach = {0}
        for _ in range(5):
            reach.update({p for e in graph if reach.intersection(e) for p in e})
        if reach != vertices:
            continue
        if any(p <= graph for p in paths):
            counts["chain"] += 1
        else:
            assert any(req <= graph and not bad.intersection(graph)
                       for req, bad in forks)
            counts["fork"] += 1
    print("six sites", dict(sorted(counts.items())))


def test(width, bridges):
    groups = []
    n = 0
    for w in width:
        groups.append(range(n, n+w))
        n += w
    adj = [0]*n
    for g in groups:
        for a, b in combinations(g, 2):
            adj[a] |= 1 << b
            adj[b] |= 1 << a
    y, x, r, s, u, v = [i for g in groups for i in g[:2]]
    for a, b in [[(x, r), (s, u)], [(x, r), (r, u)],
                 [(x, r), (r, u), (x, u)]][bridges]:
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    @cache
    def invariants(m):
        if not m:
            return 0, 0
        i = m & -m
        rest = m-i
        nbrs = adj[i.bit_length()-1] & rest
        a, b = invariants(rest)
        a = max(a, 1+invariants(rest-nbrs)[0])
        while nbrs:
            j = nbrs & -nbrs
            b = max(b, 1+invariants(rest-j)[1])
            nbrs -= j
        return a, b

    full = (1 << n)-1
    reduced = full - sum(1 << t for t in [x, y, r, s, u, v])
    a, b = invariants(full)
    ah, bh = invariants(reduced)
    assert a == ah == 3 and ah+bh == n-6 and n-a-b == 3
    jumps = [(1 << i | 1 << j, 1 << k)
             for i, j, k in permutations(range(n), 3)
             if (adj[j] >> i & 1) and (adj[j] >> k & 1)]

    @cache
    def best(m):
        return max((best(m ^ e ^ t) for e, t in jumps if m & (e | t) == e),
                   default=m.bit_count())

    f = max(best(full-(1 << j)) for j in range(n))
    assert f*2 >= a
    return f


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    classify()
    scores = Counter(test([4-(i == k) for i in range(3)], b)
                     for b in range(3) for k in range(4))
    print("gap three", sum(scores.values()), "terminal maxima", dict(sorted(scores.items())))
