"""Original five moves on small boards for Hub.md."""
from functools import cache
from heapq import heappop, heappush
from itertools import combinations, permutations


def price(n, edges, other):
    # Vertices 0 and 1 are x and y. Store occupancy as a mask.
    mask = (1 << n)-1
    adj = [set() for _ in range(n)]
    pairs = []
    for u, v in edges:
        assert 0 <= u < v < n
        adj[u].add(v)
        adj[v].add(u)
        pairs.append((1 << u) | (1 << v))
    assert adj[0] == {1}
    moves = [(0, 1, 0), (1, 0, int(not other)), (3, 0, 1+int(other)),
             (1, 2, int(not other))]
    for j in range(n):
        moves.extend(((1 << i) | (1 << j), 1 << k, 1)
                     for i, k in permutations(adj[j], 2))
    moves = set(moves)
    todo, dist = [(0, mask)], {mask: 0}
    while todo:
        d, s = heappop(todo)
        if d != dist[s]:
            continue
        if all(s & e != e for e in pairs):
            return d
        for left, right, cost in moves:
            if s & left == left and not s & right:
                new = s ^ left ^ right
                if new not in dist or dist[new] > d+cost:
                    dist[new] = d+cost
                    heappush(todo, (d+cost, new))
    raise AssertionError("No terminal")


def test(orders):
    r = 2
    edges = [(0, 1)]
    for q in orders:
        edges.extend(combinations(range(r, r+q), 2))
        r += q
    edges += [(1, i) for i in range(2, r)]
    t = sum(q-1 for q in orders)
    assert t == 10 and sum((q-1)//2 for q in orders) >= 4
    m, a = [price(r, edges, other) for other in (False, True)]
    assert (m, a) == (9, 7)
    print("cliques", orders, m, a)


def exhaustive(n):
    pairs = list(combinations(range(n), 2))
    sharp = valid = 0
    for mask in range(1 << len(pairs)):
        original = [uv for i, uv in enumerate(pairs) if mask >> i & 1]
        edges = [(0, 1)] + [(1, i+2) for i in range(n)]
        edges += [(u+2, v+2) for u, v in original]
        arcs = [(1 << u) | (1 << v) for u, v in original]

        @cache
        def nu(h):
            return max([0]+[1+nu(h ^ e) for e in arcs if e & h == e])

        covers = [(h.bit_count(), nu(h)) for h in range(1 << n) if all(e & h for e in arcs)]
        t = min(h for h, _ in covers)
        enough = max(z for h, z in covers if h == t) >= (2*t+2)//5
        m, a = [price(n+2, edges, other) for other in (False, True)]
        assert a == min(max(h-z, (2*h+3)//3) for h, z in covers)
        low = (4*t+7)//5
        assert m >= low and (not enough or m == low)
        assert any(2*m >= 2*h+1-z for h, z in covers)
        sharp += m == low
        valid += enough
    print("labelled", n, 1 << len(pairs), valid, sharp)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for size in range(1, 6):
        exhaustive(size)
    test([11])
    test([6, 6])
    test([4, 4, 5])
