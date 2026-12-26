"""Two simultaneous guarantees by search on occupation sets, without word tables."""
from itertools import permutations

from check_small_fans import roots, tables, tree


def check(n, edges):
    at, size, pair = tables(n)
    stable = (1 << (1 << n))-1
    adj = [[] for _ in range(n)]
    for i, j in edges:
        stable &= ~pair[i, j]
        adj[i].append(j)
        adj[j].append(i)
    alpha = max(j for j, masks in enumerate(size) if stable & masks)
    good = stable & size[alpha]
    for i in range(n):
        good |= (good & at[i]) >> (1 << i)
    jumps = [(at[i] & at[j] & ~at[k], (1 << k)-(1 << i)-(1 << j))
             for j in range(n) for i, k in permutations(adj[j], 2)]
    full = (1 << n)-1
    starts = [1 << (full-1), sum(1 << (full-1-(1 << i)) for i in adj[0])]
    ok = False
    restricted = n+1
    for u, reached in enumerate(starts):
        while True:
            old = reached
            for legal, step in jumps:
                s = reached & legal
                reached |= s << step if step > 0 else s >> -step
            if reached == old:
                break
        for g, masks in enumerate(size):
            if reached & masks & good:
                excess = alpha-g-u
                restricted = min(restricted, excess)
                if 4*excess <= n-1 and 4*(alpha-g) <= n+1:
                    ok = True
    assert ok

    # At most m paid steps, including any number of zero-cost insertions.
    reached = 1 << full
    for m in range(n+1):
        reached |= (reached & ~at[0]) << 1
        if reached & good:
            assert m+alpha-n <= restricted
            return m+alpha-n, restricted
        before = reached
        reached |= (before & at[0]) >> 1
        for i in adj[0]:
            reached |= (before & at[0] & at[i]) >> ((1 << i)+1)
            reached |= (before & at[0] & ~at[i]) << ((1 << i)-1)
        for legal, step in jumps:
            s = before & legal
            reached |= s << step if step > 0 else s >> -step
    raise AssertionError("no terminal")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    total = 0
    for n in range(2, 13):
        cases = [check(n, tree(t)[1]) for t in roots(n)]
        a, b = map(max, zip(*cases))
        print(n, len(cases), a, b)
        if n < 9:
            assert 5*a <= n
        if n == 9:
            assert a == 2
        total += len(cases)
    print("rooted trees", total)
