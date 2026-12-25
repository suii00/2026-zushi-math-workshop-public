"""Test Quarter.md, using canonical vertex sets on all labelled boards."""
from functools import cache
from itertools import combinations, permutations

from check_components import connected, finish
from collections import Counter


def audit(n):
    vertices = set(range(n))
    edges = list(combinations(range(n), 2))
    graphs = states = isolated = assignments = tight = third = half = 0
    stats = Counter()
    for bits in range(1 << len(edges)):
        adj = [set() for _ in vertices]
        for i, (a, b) in enumerate(edges):
            if bits >> i & 1:
                adj[a].add(b)
                adj[b].add(a)
        if not connected(adj, vertices):
            continue
        graphs += 1
        moves = [(1 << a | 1 << b, 1 << c)
                 for b in vertices for a, c in permutations(adj[b], 2)]

        @cache
        def best(s):
            return max((best(s ^ ab ^ c) for ab, c in moves
                        if s & ab == ab and not s & c), default=s.bit_count())

        def value(p):
            return best(sum(1 << i for i in p))

        for k in range(1, n):
            p = set(range(k))
            iso = sum(not (adj[i] & p) for i in p)
            assert iso <= finish(adj, p, stats) <= value(p)
            states += 1
            isolated += (0 < iso < k)
            for x in range(k+1):
                xx = set(range(x))
                if any(adj[i] & xx for i in xx):
                    break
                for h in range(min(x, n-k)+1):
                    m = set(range(x, k+h))
                    if any(adj[i] & m for i in m):
                        break
                    holes = m - p
                    if not any(all(i in adj[j] for i, j in zip(sorted(holes), t))
                               for t in permutations(xx, h)):
                        continue
                    a = set(holes)
                    while True:
                        old = len(a)
                        for i in list(a):
                            a.update(adj[i] & (m | xx))
                        if len(a) == old:
                            break
                    b = (m | xx) - a
                    goal = (xx & a) | (m & b)
                    assert goal <= p and not any(adj[i] & goal for i in goal)
                    f = value(p)
                    assert len(goal) <= 3*f
                    t = value(a & p)
                    # An exact continuation on a may use outside holes.
                    # Compute the restricted optimum separately.
                    local = [(ab, c) for ab, c in moves
                             if not (ab | c) & ~sum(1 << i for i in a)]

                    @cache
                    def inside(s):
                        return max((inside(s ^ ab ^ c) for ab, c in local
                                    if s & ab == ab and not s & c),
                                   default=s.bit_count())

                    r = inside(sum(1 << i for i in a & p))
                    inside.cache_clear()
                    assert r <= t
                    assert len(m & a) <= r + len(xx & a)
                    assert r <= f and len(m) <= f + len(goal) <= 4*f
                    assignments += 1
                    tight += (4*f == len(m))
                    third += (3*f < len(m))
                    half += (2*f < len(m))
        best.cache_clear()
    print(n, graphs, states, isolated, assignments, tight, third, half, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for size in range(2, 7):
        audit(size)
