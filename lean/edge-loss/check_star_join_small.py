"""Three K4's at the ends of a tree. Direct play with the centre vacant."""
from functools import cache
from itertools import combinations, product


def run(lengths):
    p = 1+sum(lengths)
    n = 12+2*p
    center = 12
    adj = [0]*n

    def edge(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    groups = [tuple(range(h, h+4)) for h in (0, 4, 8)]
    nxt = center+1
    for length, block in zip(lengths, groups):
        for i, j in combinations(block, 2):
            edge(i, j)
        x = center
        for _ in range(length):
            edge(x, nxt)
            x = nxt
            nxt += 1
        edge(x, block[0])
    for i in range(center, center+p):
        edge(i, i+p)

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
        a, z = values(t)
        a = max(a, 1+values(t & ~near(b))[0])
        for i in bits(t & near(b)):
            z = max(z, 1+values(t-i)[1])
        return a, z

    full = (1 << n)-1
    alpha, nu = values(full)
    assert (alpha, nu) == (3+p, 6+p)
    valid = 0
    for six in combinations(range(n), 6):
        d = sum(1 << i for i in six)
        if values(d)[1] != 3 or values(full-d) != (alpha, n-6-alpha):
            continue
        valid += 1
        assert all(len(set(six) & set(b)) == 2 for b in groups)
    assert valid == 6**3

    moves = [(i+j, k) for j in bits(full) for i in bits(near(j)) for k in bits(near(j)-i)]
    start = full-(1 << center)
    seen = {start}
    todo = [start]
    while todo:
        m = todo.pop()
        for pair, end in moves:
            if m & (pair+end) != pair:
                continue
            new = m-pair+end
            if new not in seen:
                seen.add(new)
                todo.append(new)
    leaves = sum(1 << i for i in range(center+p, n))
    goals = [leaves+sum(1 << i for i in picks)
             for picks in product(*(block[1:] for block in groups))]
    assert all(m in seen and m.bit_count() == alpha and not any(near(i) & m for i in bits(m))
               for m in goals)
    return n, alpha, nu, valid, len(goals)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    for layout in ((0, 0, 2), (0, 1, 1), (0, 0, 3), (0, 1, 2), (1, 1, 1)):
        print(layout, run(layout), flush=True)
