"""A three-plus-one path or fork. Independent search in the original graph."""
from functools import cache
from itertools import combinations


def board(fork, leaves):
    r, s, x, y, u, v = 0, 1, 4, 5, 8, 9
    a, b, c, d = 12, 13, 14, 15
    n = 16+len(leaves)
    adj = [0]*n

    def edge(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    for base in (r, x, u):
        for i, j in combinations(range(base, base+4), 2):
            edge(i, j)
    for i, j in ((r, a), (a, b), (b, c), (c, x), (x if fork else y, d), (d, u)):
        edge(i, j)
    for i, p in enumerate(leaves):
        edge(p, 16+i)

    if leaves in ((12,), (15,)):
        base = r if leaves == (12,) else u
        for z in range(base, base+4):
            edge(16, z)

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
    chosen_p = 15 << a
    assert connected(chosen | chosen_p)
    edge_mask = (3 << b) if a in leaves else (3 << a)
    assert values((full-chosen) ^ edge_mask)[1]+1 == target[1]
    assert bool(adj[d] & (full-chosen)) == (d in leaves)
    valid = short = two = 0
    for selected in combinations(range(n), 6):
        dset = sum(1 << i for i in selected)
        if values(dset)[1] != 3 or values(full-dset) != target:
            continue

        valid += 1
        if any(connected(dset+sum(t)) for t in combinations(bits(full-dset), 3)):
            short += 1
        for group in combinations(bits(full-dset), 4):
            p = sum(group)
            if connected(dset | p) and values(p)[1] == 2 and values(full-dset-p)[1]+2 == target[1]:
                two += 1
    assert not short and not two

    jumps = [(i+j, k) for j in bits(full)
             for i in bits(near(j)) for k in bits(near(j)-i)]

    @cache
    def finish(m):
        return max((finish(m-p+q) for p, q in jumps if m & (p+q) == p),
                   default=m.bit_count())

    f = max(finish(full-i) for i in bits(full))
    assert 2*f >= alpha
    return n, alpha, nu, f, valid, short, two


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    for fork, leaves in ((False, (12,)), (False, (14, 15)), (False, (15,)), (True, ())):
        print(fork, leaves, board(fork, leaves), flush=True)
