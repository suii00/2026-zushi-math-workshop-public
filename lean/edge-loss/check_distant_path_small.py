"""Direct checks of the independence formulas and cost in DistantPath.md."""
from collections import Counter
from functools import cache
from itertools import combinations, product

from check_unicyclic_small import solve_component


def connected(vertices, edges):
    seen = {min(vertices)}
    while True:
        new = seen | {v for x, y in edges for u, v in ((x, y), (y, x))
                      if u in seen and v in vertices}
        if new == seen:
            return new == vertices
        seen = new


def bodies():
    # On at most three vertices every connected graph is a cactus.
    for n in range(2, 5):
        pairs = list(combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if (bits >> i) & 1]
            vertices = set(range(n))
            if all(connected(vertices - removed, edges)
                   for removed in (set(), {0}, {1})):
                yield n, edges


def formulas(n, edges, path, groups):
    adj = [0] * n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    @cache
    def alpha(s):
        if not s:
            return 0
        bit = s & -s
        t = s ^ bit
        return max(alpha(t), 1 + alpha(t & ~adj[bit.bit_length()-1]))

    def mandatory(s, x):
        return alpha(s) - alpha(s ^ (1 << x))

    p, q, v, u = path
    P, Q, U = groups[p], groups[q], groups[u]
    G = (1 << n) - 1
    H = G ^ P
    S = H ^ Q
    h = mandatory(H, q)
    j = mandatory(H, v)
    r = mandatory(P | S, p)
    assert h <= mandatory(Q, q)
    assert alpha(G) == alpha(P) - mandatory(P, p) + alpha(H) + r * (1-h)
    assert mandatory(G, p) == r * (1-h)
    if Q == 1 << q:
        T = S ^ U
        assert alpha(H) == 1 + alpha(U) - mandatory(U, u) + alpha(T)
        assert j == mandatory(T, v)
    return h, j, mandatory(G, p)


def verify():
    counts = Counter()
    base = 0
    for n, body in bodies():
        base += 1
        for left, right in product((2, 3), repeat=2):
            m = n + left + right - 1
            arm = [0, *range(n, m), 1]
            p, q, v, u, w = (arm[left+i] for i in (0, -1, 1, -2, 2))
            for mark in (None, p, q, v, u, w, "two"):
                edges = body + list(zip(arm, arm[1:]))
                groups = {x: 1 << x for x in arm}
                size = m
                if mark is not None:
                    at = p if mark == "two" else mark
                    end = at
                    for _ in range(2 if mark == "two" else 1):
                        edges.append((end, size))
                        groups[at] |= 1 << size
                        end = size
                        size += 1
                key = formulas(size, edges, (p, q, v, u), groups)
                reverse = formulas(size, edges, (p, v, q, w), groups)
                assert reverse == (key[1], key[0], key[2])
                for stem in (0, 1):
                    if stem:
                        edges.append((p, size))
                    d = solve_component(size + stem, edges, size if stem else p)[2]
                    assert 5*d <= size + stem
                    counts[key] += 1
    print("bodies", base, "boards", counts.total())
    print("by (h,j,t)", sorted(counts.items()))


if __name__ == "__main__":
    verify()
