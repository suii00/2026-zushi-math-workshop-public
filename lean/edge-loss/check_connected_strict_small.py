"""Independent checks for the path components in ConnectedStrict.md."""

from itertools import combinations_with_replacement, product

from check_simplicial_pairs_small import clique, numbers, play


def board(components, joins):
    graph = {}

    def add():
        u = 1 << len(graph)
        graph[u] = 0
        return u

    bridges = []
    active = set()
    alpha = 0
    for j, (m, a, b, c) in enumerate(components):
        assert 0 <= a <= b < m and 0 < c < m
        alpha += m
        path = [add() for _ in range(2*m-1)]
        x, y = add(), add()
        for u, v in zip(path, path[1:]):
            clique(graph, (u, v))
        clique(graph, (x, y))
        for k, u in ((a, x), (b, y)):
            clique(graph, (path[2*k], u))
            if k:
                clique(graph, (path[2*k-1], u))
        bridges.append(path[2*c-1])
        if a < c <= b:
            active.add(j)
    for j, k in joins:
        clique(graph, (bridges[j], bridges[k]))

    # Compute the matching number on the active connectors directly.
    options = [(j, k) for j, k in joins if j in active and k in active]
    extra = 0
    for take in product(range(2), repeat=len(options)):
        vertices = [v for on, e in zip(take, options) if on for v in e]
        if len(vertices) == len(set(vertices)):
            extra = max(extra, sum(take))
    full = sum(graph)
    a0, nu = numbers(graph, full)
    f = play(graph, full)
    assert a0 == alpha and nu == alpha+extra and a0 >= f and 2*f >= a0
    return len(graph), a0, nu, f


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parts = [(m, a, b, c) for m in range(2, 4)
             for a, b in combinations_with_replacement(range(m), 2)
             for c in range(1, m)]
    counts = [0, 0]
    for pair in combinations_with_replacement(parts, 2):
        n, a, b, f = board(pair, ((0, 1),))
        counts[b-a] += 1
    print("pairs", len(parts), *counts)
    u, v, w = (2, 0, 1, 1), (3, 0, 1, 2), (2, 1, 1, 1)
    for t in ((u, u, u), (u, v, u), (u, u, w), (w, v, w)):
        path = ((0, 1), (1, 2))
        print(t, board(t, path), board(t, (*path, (0, 2))))
