"""Independent check by reverse costs on hole masks, including the two global costs."""
from itertools import combinations


def receiver():
    # Bipartite description. Vertices 1..4 all touch 0.
    return [(i, v) for i in range(1, 5) for v in (0, 6 - (i > 2))]


def sender(base):
    return [(base + u, base + v) for u, v in [(1, 0), (1, 3), (1, 2), (4, 2)]]


def bits(*labels):
    return sum(1 << i for i in labels)


def prices(n, edges, expected):
    """Transitions (holes required, pegs required, paid steps, D-C)."""
    rules = {(1, 0, 0, -1), (0, 1, 1, 1)}
    for v in range(n):
        peers = [a + b - v for a, b in edges if v in (a, b)]
        if v == 0:
            for a in peers:
                rules.add((0, bits(0, a), 1, 0))
                rules.add((bits(a), 1, 1, 0))
        for a, b in combinations(peers, 2):
            rules.add((bits(a), bits(v, b), 1, 0))
            rules.add((bits(b), bits(v, a), 1, 0))
    vertices = range(1 << n)
    targets = [h for h in vertices if all(h & bits(a, b) for a, b in edges)]
    arcs = [(h, h ^ (u | v), m, q) for h in vertices for u, v, m, q in rules
            if h & (u | v) == u]
    out = []
    for den, num in [(1, 0), (4, 1), (3, 1)]:
        # Simple paths suffice. Each cycle has C <= paid steps.
        dist = [4 * len(vertices) + 1] * len(vertices)
        for h in targets:
            dist[h] = 0
        for _ in vertices:
            old = dist.copy()
            for h, k, m, q in arcs:
                dist[h] = min(dist[h], old[k] + den*m + num*q)
            if dist == old:
                break
        assert max(dist) <= 4 * len(vertices)
        assert all(dist[h] <= 0 for h in targets)
        assert all(dist[h] <= dist[k] + den*m + num*q for h, k, m, q in arcs)
        out.append(dist[0])
    assert out == expected
    print(n, 'vertices, labels at full board', out)


def witness(use_price):
    # The centre is 27. R occupies positions 0..6, S starts at each b.
    x = 27
    bases = [7, 12, 17, 22]
    edges = receiver() + [(x, 0)]
    for b in bases:
        edges.extend(sender(b) + [(x, b)])
    adj = {bits(u, v) for u, v in edges}
    assert len(adj) == 29
    holes = ordinary = double = single = 0

    def jump(i, j, k):
        nonlocal holes, ordinary
        assert i != k and bits(i, j) in adj and bits(j, k) in adj
        assert holes & bits(i, j, k) == bits(k)
        holes ^= bits(i, j, k)
        ordinary += 1

    if use_price:
        holes = bits(x)
        single = 1
    for i, b in enumerate(bases, 1):
        if use_price:
            jump(i, 0, x)
            jump(b, x, 0)
        else:
            if holes & bits(x):
                holes ^= bits(x)  # C
            assert bits(x, b) in adj and not holes & bits(x, b)
            holes |= bits(x, b)
            double += 1
            if i == 1:
                jump(3, 0, x)
                jump(6, 2, 0)
            elif i == 2:
                jump(4, 0, x)
        jump(b + 2, b + 1, b)
    assert all(holes & e for e in adj)
    m, a = ordinary + double + single, ordinary + 2 * double
    assert (m, a) == ((13, 12) if use_price else (11, 15))
    print('M', m, 'A', a, 'pegs', 28 - holes.bit_count())


if __name__ == '__main__':
    prices(7, receiver(), [3, 12, 8])
    prices(5, sender(0), [2, 9, 7])
    witness(True)
    witness(False)
