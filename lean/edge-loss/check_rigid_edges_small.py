"""Direct graph and move checks for RigidEdges.md."""

from itertools import combinations

from check_simplicial_pairs_small import bits, clique, numbers, play


def small(n):
    full = (1 << n)-1
    edges = list(combinations(bits(full), 2))
    connected = ke = applies = nonempty = tests = 0
    for label in range(1 << len(edges)):
        g = {i: 0 for i in bits(full)}
        for bit in bits(label):
            i, j = edges[bit.bit_length()-1]
            g[i] |= j
            g[j] |= i
        seen = front = 1
        while front:
            u = front & -front
            front = (front-u) | (g[u] & ~seen)
            seen |= g[u]
        if seen != full:
            continue
        connected += 1
        nu = [0]*(full+1)
        nb = [0]*(full+1)
        alpha = 0
        maximum = []
        for s in range(1, full+1):
            i = s & -s
            nb[s] = g[i] | nb[s-i]
            if not s & nb[s]:
                if s.bit_count() > alpha:
                    alpha, maximum = s.bit_count(), []
                if s.bit_count() == alpha:
                    maximum.append(s)
            nu[s] = nu[s-i]
            for j in bits(g[i] & s):
                nu[s] = max(nu[s], 1+nu[s-i-j])
        if alpha+nu[full] != n:
            continue
        ke += 1
        f = sum(i for i in bits(full) if nu[full-i] == nu[full])
        e = nb[f]
        assert not f & e and all(s & f == f for s in maximum)
        r = full-f-e
        assert 2*nu[r] == r.bit_count()
        s = e
        while s:
            assert (nb[s] & f).bit_count() > s.bit_count()
            s = (s-1) & e
        if any((g[i] & r).bit_count() != 1 for i in bits(r)):
            continue
        applies += 1
        if not r:
            continue
        nonempty += 1
        assert len(maximum) == 1 << nu[r]
        pairs = [i | (g[i] & r) for i in bits(r) if i < (g[i] & r)]
        # Neighbours of a new vertex outside E, all of them in R.
        s = r
        while True:
            assert all(s & t for t in maximum) == any(s & p == p for p in pairs)
            tests += 1
            if not s:
                break
            s = (s-1) & r
    return connected, ke, applies, nonempty, tests


def example(lengths, links, assignments):
    g = {}

    def vertex():
        u = 1 << len(g)
        g[u] = 0
        return u

    groups, connect, rigid = [], [], []
    for m in lengths:
        path = [vertex() for _ in range(2*m-1)]
        for u, v in zip(path, path[1:]):
            clique(g, (u, v))
        connect.extend(path[1::2])
        groups.append([path[0]])
        groups.extend([path[j], path[j-1]] for j in range(2, len(path), 2))
    for i, j in links:
        p, q = vertex(), vertex()
        clique(g, (p, q))
        rigid.append([p, q])
        clique(g, (p, connect[i]))
        if j is not None:
            clique(g, (q, connect[j]))
    for a, b in assignments:
        x, y = vertex(), vertex()
        clique(g, (x, y))
        for v, j in ((x, a), (y, b)):
            (groups[j] if j >= 0 else rigid[-j-1]).append(v)
    for t in groups+rigid:
        clique(g, t)
    full = sum(g)
    alpha, nu = numbers(g, full)
    f = play(g, full)
    assert alpha == sum(lengths)+len(links)
    assert len(g)-alpha-nu <= len(assignments)
    assert alpha >= f and 2*f >= alpha
    return len(g), alpha, nu, f


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for order in range(2, 7):
        print("graphs", order, *small(order))
    examples = [
        ((3,), [(0, None)], [(-1, 2), (0, 1), (0, 2)]),
        ((3,), [(0, 1)], [(0, 0), (1, 1), (2, 2)]),
        ((3,), [(0, None), (1, None), (1, 0)], [(-1, 0), (-2, 1), (-3, 2)]),
        ((2, 2), [(0, 1)], [(-1, 1), (0, 0), (3, 3)]),
        ((2, 2), [(0, 1)], [(-1, -1), (0, 1), (2, 3)]),
        ((2, 2), [(0, 1), (1, None)], [(-1, -2), (-2, -2), (1, 1)]),
    ]
    for j, data in enumerate(examples, 1):
        print("board", j, *example(*data))
