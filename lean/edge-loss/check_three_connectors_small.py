"""Three connectors and a branch vertex. Direct search, independent of the tables."""
from functools import cache
from itertools import combinations


def board(kind, leaf):
    r, s, x, y, u, v = 0, 1, 4, 5, 8, 9
    left, middle, right = 12, 13, 14
    n = 15+leaf
    adj = [0]*n

    def edge(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    for base in (r, x, u):
        for i, j in combinations(range(base, base+4), 2):
            edge(i, j)
    edge(left, middle)
    edge(middle, right)
    contacts = {'one': (left, right, right), 'two': (right, left, left),
                'three': (left, middle, right)}
    for i, j in zip((r, x, u), contacts[kind]):
        edge(i, j)
    if leaf:
        edge(right, 15)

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
    assert (a, b) == (5, 7+leaf)
    chosen_pairs = [(r, s), (x, y), (u, v), (left, middle)]
    if leaf:
        chosen_pairs.append((right, 15))
    else:
        assert 1+values((full-chosen) & ~(3 << 13))[1] == target[1]
    rest = full
    for i, j in chosen_pairs:
        assert (rest >> i & 1) and (rest >> j & 1) and (adj[i] >> j & 1)
        rest -= (1 << i) + (1 << j)
    assert len(chosen_pairs)+values(rest)[1] == b
    valid = short = 0
    for selected in combinations(range(n), 6):
        d = sum(1 << i for i in selected)
        if values(d)[1] != 3 or values(full-d) != target:
            continue
        valid += 1
        if any(connected(d+sum(t)) for t in combinations(bits(full-d), 2)):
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
    for k in (0, 1):
        for shape in ('one', 'two', 'three'):
            print(shape, k, board(shape, k), flush=True)
