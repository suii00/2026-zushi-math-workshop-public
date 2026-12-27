"""Three pairs within distance two of one centre. No table code."""
from functools import cache
from itertools import combinations


def board(d):
    assert d in (2, 3)
    r, s, x, y, u, v = 0, 1, 4, 5, 8, 9
    a, centre, b, c = 12, 13, 14, 15
    n = 20 if d == 2 else 18
    adj = [0]*n

    def edge(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    for base in (r, x, u):
        for i, j in combinations(range(base, base+4), 2):
            edge(i, j)
    for i, j in ((r, a), (x, b), (u, c)):
        for z in range(i, i+4):
            edge(z, j)
        edge(j, centre)
    for i in range(2):
        edge(14+i, 16+i)

    if d == 3:
        edge(b, c)
    else:
        edge(18, 19)
        for i in (x, u):
            for z in range(i, i+3):
                edge(18, z)
        edge(19, centre)

    def sum_bits(values):
        result = 0
        for v in values:
            result |= v
        return result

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
    alpha, nu = values(full)
    assert n-alpha-nu == 3
    target = alpha, n-6-alpha
    chosen = sum(1 << i for i in (r, s, x, y, u, v))
    assert values(full-chosen) == target
    assert (alpha, nu) == ((7, 10) if d == 2 else (6, 9))
    assert 1+values((full-chosen) & ~(3 << 12))[1] == target[1]

    def reach(m):
        return m | sum_bits(near(z) for z in bits(m))

    def distance(m, t):
        for i in range(5):
            if m & t:
                return i
            m = reach(m)
        return 5

    assert reach(reach(1 << centre)) == full
    valid = short = 0
    for selected in combinations(range(n), 6):
        dset = sum(1 << i for i in selected)
        if values(dset)[1] != 3 or values(full-dset) != target:
            continue

        assert connected(dset | (15 << 12))
        groups = [dset & (15 << base) for base in (r, x, u)]
        assert all(g.bit_count() == 2 for g in groups)
        assert sorted(distance(j, k) for j, k in combinations(groups, 2)) == [d, 4, 4]
        valid += 1
        if any(connected(dset+sum(t)) for t in combinations(bits(full-dset), 3)):
            short += 1
    assert valid == (54 if d == 2 else 216) and not short

    jumps = [(i+j, k) for j in bits(full)
             for i in bits(near(j)) for k in bits(near(j)-i)]

    @cache
    def finish(m):
        return max((finish(m-p+q) for p, q in jumps if m & (p+q) == p),
                   default=m.bit_count())

    f = max(finish(full-i) for i in bits(full))
    assert f == alpha
    return n, alpha, nu, f, valid, short


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    for k in (2,3):
        print(k, board(k), flush=True)
