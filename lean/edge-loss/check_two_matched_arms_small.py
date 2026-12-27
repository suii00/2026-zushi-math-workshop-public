"""Two matched arms or three paths in a triangle. Direct search on sets of vertices."""
from functools import cache
from itertools import combinations


def matching_cases():
    edges = [(i, (i+1) % 6) for i in range(6)]
    arms = set(edges[::2])
    crosses = set(edges[1::2])
    valid = flip = 0
    for mask in range(64):
        chosen = {e for i, e in enumerate(edges) if mask >> i & 1}
        if len({x for e in chosen for x in e}) != 2*len(chosen):
            continue
        valid += 1
        if crosses <= chosen:
            assert chosen == crosses
            chosen = arms
            flip += 1
        assert crosses - chosen
    assert (valid, flip) == (18, 1)
    return valid, flip


def board(kind):
    r, s, x, y, u, v = 0, 1, 4, 5, 8, 9
    ring = isinstance(kind, int)
    n = 18 if ring else 16
    adj = [0]*n

    def edge(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    for base in (r, x, u):
        for i, j in combinations(range(base, base+4), 2):
            edge(i, j)
    if ring:
        for i, hub in enumerate((r, x, u)):
            left, right = 12+(2*i-1) % 6, 12+2*i
            edge(hub, left)
            edge(hub, right)
            edge(right, right+1)
            if kind >> i & 1:
                edge(left, right)
    else:
        for a, b in ((r, 12), (12, 13), (13, x), (14, 15), (15, u)):
            edge(a, b)
        edge(y if kind == 'path' else x, 14)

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
    assert (a, b) == ((6, 9) if ring else (5, 8))
    assert 2+values((full-chosen) & ~(15 << 12))[1] == target[1]
    if ring:
        for i, j in combinations((r, x, u), 2):
            near_i, near_j = adj[i], adj[j]
            assert not (near_i & near_j) and not (near_i >> j & 1)
            assert any(near(z) & near_j for z in bits(near_i))
    valid = short = 0
    for selected in combinations(range(n), 6):
        d = sum(1 << i for i in selected)
        if values(d)[1] != 3 or values(full-d) != target:
            continue
        valid += 1
        if any(connected(d+sum(t)) for t in combinations(bits(full-d), 3)):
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
    print('matchings, flips', matching_cases())
    for shape in ('path', 'fork', *range(8)):
        print(shape, board(shape), flush=True)
