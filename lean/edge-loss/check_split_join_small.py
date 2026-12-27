"""Check the two alternating shapes directly on small boards."""
from functools import cache
from itertools import combinations


def examine(kind, layout):
    r, s, x, y, u, v, c, d = 0, 1, 4, 5, 8, 9, 12, 13
    edges = set()

    def add(i, j):
        edges.add(tuple(sorted((i, j))))

    def clique(points):
        for i, j in combinations(points, 2):
            add(i, j)

    if layout == 'common':
        # The three targets a,c,d each have a private triangle at their mate.
        r, s, x, y, u, v = range(6)
        a, c, d = 6, 10, 14
        n = 18
        for h in (a, c, d):
            add(h, h+1)
            clique((h+1, h+2, h+3))
        for i, j, p, q in ((r, s, a, c), (x, y, c, d), (u, v, d, a)):
            add(i, j)
            for endpoint in (i, j):
                add(endpoint, p)
                add(endpoint, q)
    else:
        for h in (r, x, u):
            clique(range(h, h+4))
        n = 14
        if layout == 'shared':
            add(c, 14)
            add(d, 14)
            n = 15
        elif layout == 'forced':
            add(c, 14)
            clique((14, 15, 16))
            n = 17
        elif layout == 'two':
            add(c, 14)
            add(d, 15)
            n = 16
        elif layout == 'one':
            add(c, 14)
            n = 15
        else:
            assert layout == 'none'
    for i, j in ((r, c), (x, c), (d, y if kind == 'path' else x), (d, u)):
        add(i, j)

    adj = [0]*n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    def bits(m):
        while m:
            lo = m & -m
            yield lo
            m -= lo

    def near(bit):
        return adj[bit.bit_length()-1]

    @cache
    def values(m):
        if not m:
            return 0, 0
        i = m & -m
        rest = m-i
        a0, b0 = values(rest)
        a0 = max(a0, 1+values(rest & ~near(i))[0])
        for j in bits(near(i) & rest):
            b0 = max(b0, 1+values(rest-j)[1])
        return a0, b0

    def connected(m):
        seen = todo = m & -m
        while todo:
            p = todo & -todo
            fresh = near(p) & m & ~seen
            todo = (todo-p) | fresh
            seen |= fresh
        return seen == m

    full = (1 << n)-1
    alpha, nu = values(full)
    selected = sum(1 << i for i in (r, s, x, y, u, v))
    h = full-selected
    needed = alpha, n-6-alpha
    assert values(h) == needed
    assert n-alpha-nu == (2 if kind == 'path' and layout == 'none' else 3)
    if layout == 'common':
        for i in (c, d, a):
            assert values(h-(1 << i))[0] < alpha
        for i in (s, v):
            assert adj[i] & h & ~(1 << c | 1 << d) == 1 << a
    if layout == 'forced':
        assert values(h-(1 << c))[0] < alpha and not adj[d] & h

    valid = short = adjacent = 0
    for vertices in combinations(range(n), 6):
        z = sum(1 << i for i in vertices)
        if values(z)[1] != 3 or values(full-z) != needed:
            continue
        valid += 1
        if connected(z) or any(connected(z | i) for i in bits(full-z)):
            short += 1
        if any(connected(z | i | j) for i in bits(full-z)
               for j in bits((full-z) & near(i)) if j > i):
            adjacent += 1

    moves = [(i | j, k) for j in bits(full)
             for i in bits(near(j)) for k in bits(near(j)-i)]

    @cache
    def best(m):
        return max((best(m-p+q) for p, q in moves if m & (p|q) == p),
                   default=m.bit_count())

    score = max(best(full-i) for i in bits(full))
    assert 2*score >= alpha
    assert not short
    assert bool(adjacent) == (layout == "one" and kind == "path")
    return n, alpha, nu, score, valid, short, adjacent


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    for setup in ('none', 'one', 'two', 'shared', 'forced', 'common'):
        for shape in ('path', 'fork'):
            if setup != 'common' or shape == 'path':
                print(shape, setup, examine(shape, setup), flush=True)
