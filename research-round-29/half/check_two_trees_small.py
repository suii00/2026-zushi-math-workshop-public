"""Check explicit two-tree instances directly from the jump rule."""
from functools import cache
from itertools import combinations


def graph(q, r, k):
    m = q + r
    n = 2*m - 2 + 2*k
    edges = set()

    def put(x, y):
        edges.add(tuple(sorted((x, y))))

    p = m
    for start, size in ((0, q), (q, r)):
        for x in range(start, start + size - 1):
            put(x, p)
            put(x + 1, p)
            p += 1
    assert p == 2*m - 2
    edges.update(combinations(range(p, n), 2))
    for j in range(k):
        u = p + 2*j
        put(u, j % q)
        put(u, q)
        put(u + 1, q + j % r)
        put(u + 1, 0)
    return n, edges


def direct(q, r, k):
    n, edges = graph(q, r, k)
    m = q + r
    mask = (1 << n) - 1
    independent = [True] * (1 << n)
    adj = [0]*n
    for x, y in edges:
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    for state in range(1, mask + 1):
        x = state.bit_length() - 1
        smaller = state ^ (1 << x)
        independent[state] = independent[smaller] and not state & adj[x]
    assert [s for s in range(1 << n)
            if independent[s] and s.bit_count() >= m] == [(1 << m) - 1]

    @cache
    def matching(state):
        if not state:
            return 0
        x = state.bit_length() - 1
        smaller = state ^ (1 << x)
        return max([matching(smaller)] +
                   [1 + matching(smaller ^ (1 << y)) for y in range(x)
                    if adj[x] & smaller & (1 << y)])

    assert matching(mask) == n // 2
    assert matching(mask ^ ((1 << m) - 1)) == k

    @cache
    def solve(state):
        if independent[state]:
            return state.bit_count()
        best = 0
        for x, y in edges:
            if (state >> x) & (state >> y) & 1:
                vacant = (adj[x] | adj[y]) & ~state
                while vacant:
                    z = vacant & -vacant
                    vacant -= z
                    after = state ^ (1 << x) ^ (1 << y) ^ z
                    best = max(best, solve(after))
                    if best == m:
                        return best
        assert best
        return best

    values = [solve(mask ^ (1 << h)) for h in range(2*m - 2, n)]
    assert 2*max(values) >= m
    print(q, r, k, n, m, k-1, values)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for case in [(1, 1, 1), (1, 2, 2), (2, 2, 2), (3, 3, 2),
                 (3, 3, 3), (1, 3, 4), (2, 3, 4)]:
        direct(*case)
