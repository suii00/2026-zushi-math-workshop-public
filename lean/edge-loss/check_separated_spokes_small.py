"""Independent boards for SeparatedSpokes.md, without the local tables."""
from functools import cache
from itertools import combinations


def bits(m):
    while m:
        i = m & -m
        yield i
        m -= i


def board(lengths):
    # h=1 (a bit), with a pendant neighbour. Each arm terminates in K4.
    adj = {}
    pairs = 0
    choices = []

    def vertex(parent=0):
        v = 1 << len(adj)
        adj[v] = parent
        if parent:
            adj[parent] |= v
        return v

    h = vertex()
    vertex(h)
    for arm in lengths:
        r = h
        available = []
        for _ in range(int(arm[0])-1):
            r = vertex(r)
            available.append(r)
            if arm.endswith('E'):
                available.append(vertex(r))
        clique = [vertex(r), vertex(), vertex(), vertex()]
        pairs += sum(clique[:2])
        for x, y in combinations(clique, 2):
            adj[x] |= y
            adj[y] |= x
        choices.append(sum(available+clique))

    @cache
    def numbers(m):
        if not m:
            return 0, 0
        v = m & -m
        alpha, nu = numbers(m-v)
        alpha = max(alpha, 1+numbers((m-v) & ~adj[v])[0])
        for u in bits(adj[v] & m):
            nu = max(nu, 1+numbers(m-v-u)[1])
        return alpha, nu

    n = len(adj)
    t = len(lengths)
    full = (1 << n)-1
    alpha, nu = numbers(full)
    goal = alpha, n-2*t-alpha
    assert n-alpha-nu == t and numbers(full-pairs) == goal
    # Enumerate all choices of a single edge per arm. Can a better
    # choice reduce the sum of the three distances from h?
    dist = {h: 0}
    queue = [h]
    for p in queue:
        for v in bits(adj[p]):
            if v not in dist:
                dist[v] = dist[p]+1
                queue.append(v)

    def best(i=0, m=full):
        if i == t:
            return 0 if numbers(m) == goal else n
        branch = choices[i]
        return min(min(dist[u], dist[v])+best(i+1, m-u-v)
                   for v in bits(branch) for u in bits(branch & adj[v]) if v < u)

    shortest = best()
    assert shortest == sum(int(arm[0]) for arm in lengths)
    jumps = [(i+j, z) for j in adj for i in bits(adj[j]) for z in bits(adj[j]-i)]

    @cache
    def final(m):
        return max((final(m-p+z) for p, z in jumps if m & (p+z) == p),
                   default=m.bit_count())

    f = max(final(full-i) for i in bits(full))
    assert alpha >= f and 2*f >= alpha
    return n, alpha, nu, f, shortest


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    for arms in ('123', '222', ('1', '2E', '3E'), '333'):
        print(arms, board(arms), flush=True)
