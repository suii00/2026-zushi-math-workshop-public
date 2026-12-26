"""All labelled graphs through seven vertices with the fixed edge 01.

The root is 0. Check the game without tables, also testing the independence
number used for components of size one adjacent to both endpoints.
"""
from collections import Counter
from itertools import combinations
from check_cactus_apex_small import direct
from check_tricyclic_contact_small import independent


def components(n, edges):
    adj = {i: set() for i in range(2, n)}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)

    # An edge can lie on at most one simple cycle.
    def paths(x, target, seen):
        if x == target:
            return 1
        return sum(paths(y, target, seen | {y}) for y in adj[x] - seen)

    if any(paths(a, b, {a}) > 2 for a, b in edges):
        return None
    unseen = set(adj)
    groups = []
    while unseen:
        start = unseen.pop()
        todo = [start]
        for x in todo:
            for y in adj[x] & unseen:
                unseen.remove(y)
                todo.append(y)
        groups.append(sum(1 << (i-2) for i in todo))
    return groups


def verify(n):
    pairs = list(combinations(range(2, n), 2))
    counts = Counter()
    limit = 1 << (n-2)
    contacts = [[(p, i+2) for i in range(n-2) if bits >> i & 1]
                for p in (0, 1) for bits in range(limit)]
    for bits in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if bits >> i & 1]
        groups = components(n, edges)
        if groups is None:
            continue
        sets = independent(n-2, [(a-2, b-2) for a, b in edges])
        alpha = max(z.bit_count() for z in sets)
        maxima = [z for z in sets if z.bit_count() == alpha]
        gains = [int(any(not z & c for z in maxima)) for c in range(limit)]
        for x in range(limit):
            left = [(0, 1)] + edges + contacts[x]
            for y in range(limit):
                if not all(c & (x | y) for c in groups):
                    continue
                a, m, forced = direct(n, left + contacts[limit+y])
                assert a == alpha + max(gains[x], gains[y])
                assert forced == (gains[x] > gains[y])
                assert 5*(m+a-n) <= n
                if any(c.bit_count() == 1 and c & x & y for c in groups):
                    counts['common'] += 1
                elif not x or not y:
                    counts['bridge'] += 1
                elif len(groups) > 1:
                    counts['split'] += 1
                else:
                    counts['connected'] += 1
    print(n, counts.total(), sorted(counts.items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    for order in range(2, 8):
        verify(order)
