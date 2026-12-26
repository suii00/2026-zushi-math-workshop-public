"""Direct checks for the two-gap case. No branch tables or exchanges."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations

from check_small_fans import masks, roots, tables, tree


def verify(n, edges, count):
    at, size, pair = tables(n)
    adj = [0]*n
    available = (1 << (1 << n))-1
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
        available &= ~pair[min(i, j), max(i, j)]

    def largest(states):
        return max(i for i, s in enumerate(size) if s & states)

    @cache
    def matching(s):
        if not s:
            return 0
        i = next(masks(s))
        r = s ^ (1 << i)
        return max([matching(r)] + [1 + matching(r ^ (1 << j)) for j in masks(adj[i] & r)])

    count["graphs"] += 1
    full = (1 << n)-1
    alpha = largest(available)
    nu = matching(full)
    if n-alpha-nu != 2:
        return
    count["gap two"] += 1
    pairs = adjacent = 0
    for (x, y), (u, v) in combinations(edges, 2):
        if len({x, y, u, v}) != 4:
            continue
        if not (available & size[alpha] & ~(at[x] | at[y] | at[u] | at[v])):
            continue
        outside = (1 << u) | (1 << v)
        h = full ^ outside ^ (1 << x) ^ (1 << y)
        if alpha + matching(h) != n-4:
            continue
        pairs += 1
        adjacent += bool((adj[x] | adj[y]) & outside)
    assert pairs
    count["adjacent" if adjacent else "separated only"] += 1
    count["decompositions"] += pairs
    count["path decompositions"] += adjacent

    # All one-hole starts and every ordinary jump, until closure.
    jumps = [(at[i] & at[j] & ~at[k], (1 << k)-(1 << i)-(1 << j))
             for j in range(n) for i, k in permutations(masks(adj[j]), 2)]
    states = size[n-1]
    while True:
        old = states
        for start, delta in jumps:
            src = states & start
            states |= src << delta if delta > 0 else src >> -delta
        if old == states:
            break
    f = largest(states & available)
    assert 2*f >= alpha, (n, edges)
    count["tight"] += 2*f == alpha


def main():
    count = Counter()
    for n in range(5, 9):
        for shape in roots(n):
            _, base, chords = tree(shape)
            for k in range(len(chords)+1):
                for more in combinations(chords, k):
                    verify(n, base.union(more), count)
    print(dict(count))
    for m in (1, 2, 3):
        n = 8+2*m
        count = Counter()
        edges = set(combinations(range(4), 2)) | set(combinations(range(n-4, n), 2))
        edges.update((i, i+1) for i in range(3, n-4))
        verify(n, edges, count)
        assert count["separated only"] == 1
        print(n, "separated", count["decompositions"])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
