"""Reach the position from full occupancy, then test every short O sequence."""

from collections import deque
from itertools import combinations, product


def bit(x):
    return 1 << x


def mask(xs):
    return sum(bit(x) for x in xs)


def board(k, single):
    assert k >= 1 and (not single or k == 1)
    adj, whites, cores, special = [], [], [], []
    preparation, repair = [], []

    def add(w):
        j = len(adj)
        adj.append(set())
        if w:
            whites.append(j)
        return j

    def join(i, j):
        assert i != j and j not in adj[i]
        adj[i].add(j)
        adj[j].add(i)

    def pair():
        i, j = add(True), add(False)
        join(i, j)
        return i, j

    def half():
        w = [add(True) for _ in range(3)]
        b = [add(False) for _ in range(3)]
        x = add(False)
        special.append(x)
        for i, j in product(w, b):
            join(i, j)
        join(b[0], b[1])
        join(w[0], x)
        repair.extend([(x, w[0], b[0]), (w[1], b[0], w[0])])
        return w, b, x

    hole = None
    for index in range(k):
        first = len(adj)
        w, b, x = half()
        v, c, y = half()
        join(x, y)
        cores.append(set(range(first, len(adj))))
        if single:
            start = x, y
            preparation.extend([(b[2], w[0], x), (b[1], b[0], w[0])])
        else:
            if index == 0:
                start = w[0], b[0]
            else:
                join(hole, b[0])
                preparation.append((w[0], b[0], hole))
            preparation.extend([(y, x, w[0]), (b[2], w[0], x), (w[1], b[1], w[0])])
            hole = w[1]
        preparation.extend([(c[2], v[0], y), (c[1], c[0], v[0])])
        if single:
            continue
        if index < k - 1:
            for _ in range(10):
                u, z = pair()
                join(hole, z)
                preparation.append((u, z, hole))
                hole = u
        else:
            _, p = pair()
            _, q = pair()
            join(hole, q)
            join(p, q)
            preparation.append((p, q, hole))
    return adj, whites, special, cores, start, preparation, repair


def legal(adj, occupied, moves):
    for a, b, c in moves:
        assert a != c and {a, c} <= adj[b]
        assert occupied & bit(a) and occupied & bit(b) and not occupied & bit(c)
        occupied ^= mask((a, b, c))
    return occupied


def enlarge(adj, region, r):
    for _ in range(r):
        region = region.union(*(adj[x] for x in region))
    return region


def layers(adj, initial, region):
    # Distinct states reached in exactly j moves. Use every oriented 3-path.
    moves = [(bit(i) | bit(j), bit(k)) for j, neighbors in enumerate(adj)
             for i, k in product(neighbors, repeat=2) if i != k]
    conflicts = [bit(i) | bit(j) for i, j in combinations(region, 2) if j in adj[i]]
    layer, counts = {initial}, []
    for _ in range(4):
        assert all(any(p & e == e for e in conflicts) for p in layer)
        counts.append(len(layer))
        layer = {p ^ a ^ b for p in layer for a, b in moves if p & (a | b) == a}
    assert any(all(p & e != e for e in conflicts) for p in layer)
    return counts + [len(layer)]


def optimum(adj, root):
    # 0/1 shortest paths with the five original operations, for n = 14 only.
    assert len(adj) == 14
    full = (1 << len(adj)) - 1
    dist = [None] * (full+1)
    dist[full] = 0
    queue = deque([full])
    N = [mask(x) for x in adj]

    def visit(q, step):
        if dist[q] is None or dist[q] > dist[p]+step:
            dist[q] = dist[p]+step
            (queue.append if step else queue.appendleft)(q)

    while queue:
        p = queue.popleft()
        if p & bit(root):
            visit(p ^ bit(root), 1)
            for j in adj[root]:
                visit(p ^ bit(root) ^ bit(j), 1)
        else:
            visit(p ^ bit(root), 0)
        for j, a in enumerate(N):
            if p & bit(j):
                for i in adj[j]:
                    if p & bit(i):
                        dest = a & ~p
                        while dest:
                            b = dest & -dest
                            visit(p ^ bit(j) ^ bit(i) ^ b, 1)
                            dest -= b
    independent = [p for p in range(full+1)
                   if all(not (p & bit(j) and p & a) for j, a in enumerate(N))]
    return max(p.bit_count() for p in independent), min(
        dist[p] for p in independent if dist[p] is not None)


def check(k, single=False):
    adj, white, special, cores, (x, y), preparation, repair = board(k, single)
    n = len(adj)
    assert n == (14 if single else 34*k-16)
    assert len(white) == n//2-k
    assert y in adj[x]
    pos = legal(adj, (1 << n)-1-mask((x, y)), preparation)
    assert pos == mask(white+special)
    final = legal(adj, pos, repair)
    assert final.bit_count() == len(white)-2*k
    assert all(not (final & bit(i) and final & mask(a)) for i, a in enumerate(adj))
    regions = [enlarge(adj, g, 3) for g in cores]
    balls = [enlarge(adj, g, 7) for g in regions]
    assert all(l.isdisjoint(r) for l, r in combinations(balls, 2))
    print("board", k, n, len(white), len(preparation), len(repair), final.bit_count())
    if single:
        print("alpha, m", *optimum(adj, x))
    if k <= 3:
        for region in regions:
            print("local", *layers(adj, pos, region))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    check(1, True)
    for number in (1, 2, 3, 100):
        check(number)
