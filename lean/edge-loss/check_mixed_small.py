"""Exhaust independent sets and arbitrary positions on small general graphs."""
from functools import cache
from itertools import combinations, permutations
from collections import Counter


def adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    return adj


def connected(adj):
    todo = [0]
    for i in todo:
        todo.extend(adj[i] - set(todo))
    return len(todo) == len(adj)


def verify(adj, counts, target=None):
    n = len(adj)
    full = (1 << n) - 1
    neighbors = [sum(1 << j for j in row) for row in adj]
    moves = [((1 << x) | (1 << y), 1 << z) for y, row in enumerate(adj)
             for x, z in permutations(row, 2)]

    @cache
    def match(a, b):
        if not a or not b:
            return 0
        u = a & -a
        return max([match(a-u, b)] +
                   [1+match(a-u, b-(1 << v)) for v in adj[u.bit_length()-1] if b >> v & 1])

    sets = [a for a in range(1 << n)
            if all(not (a >> i & 1 and a & neighbors[i]) for i in range(n))]
    alpha = max(map(int.bit_count, sets))
    states = sorted(range(1 << n), key=int.bit_count)
    final = {}
    one = {full ^ (1 << j) for j in range(n)}
    for p in reversed(states):
        if p in one:
            for take, put in moves:
                if p & take == take and not p & put:
                    one.add(p ^ take ^ put)
    for p in states:
        final[p] = max((final[p ^ take ^ put] for take, put in moves
                        if p & take == take and not p & put), default=p.bit_count())
    counts['graphs'] += 1
    for a in sets:
        sat = match(a, full ^ a) == n - a.bit_count()
        best = -2*n
        for p in states:
            y = p & a
            x = p ^ y
            h = a ^ y
            score = y.bit_count() - 2*(x.bit_count() - match(x, h))
            if score > final[p]:
                raise ValueError((adj, a, p, score, final[p]))
            counts['positions'] += 1
            if p in one:
                best = max(best, score)
        if sat:
            counts['saturated sets'] += 1
            if a.bit_count() != alpha or 9*best < 9*alpha - 5*(n-alpha) - 3:
                raise ValueError((adj, a, best))
        if a == target:
            optimum = max(final[full ^ (1 << j)] for j in range(n))
            print('six-vertex tree, reachable', len(one), 'max score', best, 'F', optimum)
            if best != 1:
                raise ValueError(best)
    match.cache_clear()


if __name__ == '__main__':
    verify(adjacency(6, [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5)]),
           Counter(), (1 << 0) | (1 << 3) | (1 << 5))
    counts = Counter()
    for n in range(2, 7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            if mask.bit_count() < n-1:
                continue
            graph = adjacency(n, (pair for j, pair in enumerate(pairs) if mask >> j & 1))
            if connected(graph):
                verify(graph, counts)
    print('all labelled connected graphs, 2-6 vertices', dict(counts))
