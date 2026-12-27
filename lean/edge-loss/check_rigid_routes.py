"""Finite tests of RigidRoutes.md by subset enumeration and matching."""

from itertools import combinations, product

from check_simplicial_pairs_small import bits, clique, numbers, play


def walks(g, v, mate):
    path = {v: [v]}
    todo = [v]
    for u in todo:
        for w in bits(g[u]):
            t = mate[w]
            if t not in path:
                path[t] = path[u]+[t]
                todo.append(t)
    return path


def blockers(m):
    n = 2*m
    full = (1 << n)-1
    mate = {1 << i: 1 << (i ^ 1) for i in range(n)}
    free = [(u, v) for u, v in combinations(mate, 2) if v != mate[u]]
    ke = single = double = sets = hard = 0
    for choice in range(1 << len(free)):
        g = dict(mate)
        for i in bits(choice):
            clique(g, free[i.bit_length()-1])
        maximum = [s for s in range(full+1) if s.bit_count() == m
                   and all(g[u] & s == 0 for u in bits(s))]
        if not maximum:
            continue
        ke += 1
        reach = {u: walks(g, mate[u], mate) for u in mate}
        minimal = []
        for s in range(1, full+1):
            d = min((s & t).bit_count() for t in maximum)
            test = any(v in reach[u] for u in bits(s) for v in bits(s))
            assert test == bool(d)
            if not d:
                continue
            sets += 1
            if not any(q & s == q for q in minimal):
                minimal.append(s)
                assert s.bit_count() <= 2
                u, v = s & -s, 1 << (s.bit_length()-1)
                path = reach[u][v]
                seen = 0
                for j, w in enumerate(path):
                    if w & seen:
                        assert u == v and j >= 2
                        i = path.index(mate[w])
                        assert j >= i+2 and path[j-1] & g[path[i]]
                        single += 1
                        break
                    seen |= w | mate[w]
                else:
                    assert u != v
                    double += 1
            if d >= 2:
                sub = [q for q in minimal if q & s == q]
                assert any(not (p & q) for p, q in combinations(sub, 2)) or any(
                    (p | q | r).bit_count() == 3 and not (p & q & r)
                    for p, q, r in combinations(sub, 3))
                hard += 1
    return ke, single, double, sets, hard


def split(m):
    n = 2*m
    full = (1 << n)-1
    left = sum(1 << i for i in range(0, n, 2))
    right = full-left
    mate = {1 << i: 1 << (i ^ 1) for i in range(n)}
    free = [(u, v) for u in bits(left) for v in bits(right) if v != mate[u]]
    cases = valid = nontrivial = 0
    for choice in range(1 << len(free)):
        g = dict(mate)
        for i in bits(choice):
            clique(g, free[i.bit_length()-1])
        values = [numbers(g, full-s) for s in range(full+1)]
        # A perfect matching after splitting amounts to using two
        # neighbours per external point and matching every other vertex.
        valid_one = {}
        for s in range(full+1):
            valid_one[s] = {a | b for a in bits(s & left) for b in bits(s & right)
                            if values[a | b][1] == m-1}
            assert bool(valid_one[s]) == (values[s][0] < m)
        options = {s: [a | b for a in bits(s & left) for b in bits(s & right)]
                   for s in range(full+1)}
        for s, t in combinations(range(full+1), 2):
            cases += 1
            independent = max(values[s][0]+1, values[t][0]+1,
                              values[s | t][0]+2) <= m
            both = any(not i & j and values[i | j][1] == m-2
                       for i in options[s] for j in options[t])
            test = bool(valid_one[s] and valid_one[t] and both)
            assert test == independent
            if independent:
                valid += 1
            if both and not independent:
                nontrivial += 1
    return cases, valid, nontrivial


def double():
    total = 0
    for m in (1, 2):
        n = 2*m
        mate = {1 << i: 1 << (i ^ 1) for i in range(n)}
        free = [(u, v) for u, v in combinations(mate, 2) if v != mate[u]]
        for choice in range(1 << len(free)):
            g = dict(mate)
            for i in bits(choice):
                clique(g, free[i.bit_length()-1])
            if numbers(g, sum(g))[0] != m:
                continue
            for s, t, adjacent in product(range(1 << n), range(1 << n), range(2)):
                h = dict(g)
                x, y = 1 << n, 2 << n
                h[x], h[y] = s, t
                for u in bits(s):
                    h[u] |= x
                for u in bits(t):
                    h[u] |= y
                if adjacent:
                    clique(h, (x, y))
                if numbers(h, sum(h))[0] != m:
                    continue
                total += 1
                matched = {0}
                for u in h:
                    matched = {v | z for v in matched for z in bits(h[u] & ~v)}
                assert sum(h) in matched
    return total


def crossing():
    # A matching edge at index i is a_i b_i. b_i a_j is the arc i -> j.
    g = {1 << j: 0 for j in range(18)}

    def a(i):
        return 1 << (2*i-2)

    def b(i):
        return 1 << (2*i-1)

    for i in range(1, 7):
        clique(g, (a(i), b(i)))
    arcs = [(1, 5), (2, 5), (5, 3), (5, 4), (1, 4), (2, 3), (6, 1)]
    for i, j in arcs:
        clique(g, (b(i), a(j)))
    for i, (u, v) in enumerate(((1, 3), (2, 4), (6, 6))):
        x = 1 << (12+2*i)
        clique(g, (x, 2*x, a(u)))
        clique(g, (x, 2*x, b(v)))

    def paths(source, end):
        out = []
        todo = [[source]]
        for p in todo:
            if p[-1] == end:
                out.append(set(p))
            else:
                todo.extend(p+[j] for i, j in arcs if i == p[-1] and j not in p)
        return out

    assert all(u & v for u in paths(1, 3) for v in paths(2, 4))
    assert any(not u & v for u in paths(1, 4) for v in paths(2, 3))
    alpha, nu = numbers(g, sum(g))
    f = play(g, sum(g))
    assert (alpha, nu) == (6, 9) and 2*f >= alpha
    return len(g), alpha, nu, f


def bridge():
    g = {1 << j: 0 for j in range(10)}
    for i, j in [(0, 2), (1, 2), (3, 5), (4, 5), (2, 6), (5, 7),
                 (6, 7), (6, 8), (7, 8), (8, 9), (0, 9)]:
        clique(g, (1 << i, 1 << j))
    all_nodes = sum(g)
    assert numbers(g, all_nodes) == (5, 4)
    out = []
    for k in (8, 6):
        h = all_nodes-(3 << k)
        a, b = numbers(g, h)
        reached = 1
        for _ in range(8):
            for i in bits(reached):
                reached |= g[i] & h
        s = sum(1 for i in bits(h) if numbers(g, h-i)[1] == b)
        out.append((a, b, s, int(reached == h)))
    assert out == [(5, 3, 4, 1), (5, 3, 5, 0)]
    return out


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for size in (1, 2, 3):
        print("blockers", size, *blockers(size))
        print("split", size, *split(size))
    print("double", double())
    print("permutation", *crossing())
    print("swap", *bridge())
