"""Direct checks of three pairs joined through four extra vertices."""
from functools import cache
from itertools import combinations


def bits(m):
    while m:
        p = m & -m
        yield p
        m -= p


def board(edges, leaves, internal):
    n = 16+len(leaves)
    near = {1 << i: 0 for i in range(n)}
    full = (1 << n)-1

    def link(i, j):
        near[1 << i] |= 1 << j
        near[1 << j] |= 1 << i

    for root in (0, 4, 8):
        for i, j in combinations(range(root, root+4), 2):
            link(i, j)
    for i, j in edges:
        link(i, j)
    for i, p in enumerate(leaves):
        link(p, 16+i)

    def connected(m):
        reached = next(bits(m))
        while True:
            more = reached
            for i in bits(reached):
                more |= near[i] & m
            if more == reached:
                return reached == m
            reached = more

    @cache
    def alpha(m):
        if not m:
            return 0
        p = next(bits(m))
        return max(alpha(m-p), 1+alpha((m-p) & ~near[p]))

    @cache
    def nu(m):
        if not m:
            return 0
        p = next(bits(m))
        return max([nu(m-p)]+[1+nu(m-p-j) for j in bits(near[p] & m)])

    k, matching = alpha(full), nu(full)
    assert n-k-matching == 3
    chosen = sum(1 << i for i in (0, 1, 4, 5, 8, 9))
    arm = 15 << 12
    assert nu(chosen) == 3 and connected(chosen | arm)
    assert (alpha(full-chosen), nu(full-chosen)) == (k, n-6-k)
    assert all(12 <= i < j <= 15 and near[1 << i] & (1 << j) for i, j in internal)
    removed = sum((1 << i)+(1 << j) for i, j in internal)
    assert removed.bit_count() == 2*len(internal)
    assert nu(full-chosen-removed)+len(internal) == n-6-k

    valid = short = two = 0
    for group in combinations(near, 6):
        d = sum(group)
        h = full-d
        if (nu(d), nu(h), alpha(h)) != (3, n-6-k, k):
            continue
        valid += 1
        if any(connected(d+sum(t)) for t in combinations(bits(h), 3)):
            short += 1
        for extras in combinations(bits(h), 4):
            p = sum(extras)
            if connected(d+p) and nu(p) == 2 and nu(h-p)+2 == n-6-k:
                two += 1
    assert not short and (len(internal) == 2 or not two)

    jumps = {(i+j, k) for j in near for i in bits(near[j]) for k in bits(near[j]-i)}
    current = {full-i for i in near}
    for f in range(n-1, 0, -1):
        lower = set()
        for m in current:
            steps = [m-p+q for p, q in jumps if m & (p+q) == p]
            if not steps:
                assert 2*f >= k
                return n, k, matching, f, valid, short, two
            lower.update(steps)
        current = lower
    raise RuntimeError('no terminal set')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    for fork in (False, True):
        edges = [(0, 12), (12, 13), (13, 14), (14, 15), (15, 4), (4 if fork else 5, 8)]
        for leaves, internal in (((14, 15), [(12, 13)]), ((12, 15), [(13, 14)])):
            print(fork, internal, board(edges, leaves, internal), flush=True)
