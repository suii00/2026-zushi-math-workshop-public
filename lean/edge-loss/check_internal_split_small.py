"""A matched edge on one arm. Separate search on the original boards. No table code."""
from functools import cache
from itertools import combinations


def board(kind, mode):
    r, s, x, y, u, v = 0, 1, 4, 5, 8, 9
    other = 2 if mode == 'long' else 1
    length = 2+other
    leaves = 0 if mode == 'free' else other
    n = 12+length+leaves
    adj = [0]*n

    def edge(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    for base in (r, x, u):
        for i, j in combinations(range(base, base+4), 2):
            edge(i, j)
    q = list(range(14, 14+other))
    mid = y if kind == 'path' else x
    if mode == 'tail':
        arms = ([r, 12, 13, *q, x], [mid, u])
    else:
        arms = ([r, 12, 13, x], [mid, *q, u])
    for arm in arms:
        for i, j in zip(arm, arm[1:]):
            edge(i, j)
    for i in range(leaves):
        edge(14+i, 14+other+i)

    def bits(m):
        while m:
            b = m & -m
            yield b
            m -= b

    def near(b):
        return adj[b.bit_length()-1]

    @cache
    def values(m):
        if not m:
            return 0, 0
        b = m & -m
        t = m-b
        alpha, nu = values(t)
        alpha = max(alpha, 1+values(t & ~near(b))[0])
        for i in bits(t & near(b)):
            nu = max(nu, 1+values(t-i)[1])
        return alpha, nu

    def connected(m):
        seen = todo = m & -m
        while todo:
            b = todo & -todo
            fresh = near(b) & m & ~seen
            seen |= fresh
            todo = todo-b+fresh
        return seen == m

    full = (1 << n)-1
    a, b = values(full)
    assert n-a-b == 3
    target = a, n-6-a
    chosen = sum(1 << i for i in (r, s, x, y, u, v))
    assert values(full-chosen) == target
    assert (a, b) == (4+other, 7+leaves)
    assert 1+values((full-chosen) & ~(3 << 12))[1] == target[1]
    if mode == 'free':
        assert not (near(1 << 14) & (full-chosen))
    for i in range(leaves):
        assert near(1 << (14+other+i)) == 1 << (14+i)
    valid = short = 0
    for selected in combinations(range(n), 6):
        d = sum(1 << i for i in selected)
        if values(d)[1] != 3 or values(full-d) != target:
            continue
        valid += 1
        if any(connected(d+sum(t)) for t in combinations(bits(full-d), length-1)):
            short += 1
    assert valid and not short

    jumps = [(i+j, k) for j in bits(full)
             for i in bits(near(j)) for k in bits(near(j)-i)]

    @cache
    def finish(m):
        return max((finish(m-p+q) for p, q in jumps if m & (p+q) == p),
                   default=m.bit_count())

    f = max(finish(full-i) for i in bits(full))
    assert 2*f >= a
    return n, a, b, f, valid, short


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    for k in ('free', 'short', 'long', 'tail'):
        for shape in ('path', 'fork'):
            print(shape, k, board(shape, k), flush=True)
