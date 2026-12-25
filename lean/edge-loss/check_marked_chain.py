"""Check the short chain inequalities by complete jump search.

Vertices 0,...,n-1 run from the bottom of a block to its top.
At each vertex there may be one side leaf. The two open ends use
prescribed S or U actions, in either order, each exactly once.
"""
from collections import Counter
from functools import cache
from itertools import permutations, product


def block(bits):
    n = len(bits)
    adj = [set() for _ in range(n)]
    colors = [(n-1-i) % 2 for i in range(n)]

    def add(x, y):
        adj[x].add(y)
        adj[y].add(x)

    for i in range(n-1):
        add(i, i+1)
    for i, b in enumerate(bits):
        if b:
            colors.append(1-colors[i])
            adj.append(set())
            add(i, len(adj)-1)

    full = (1 << len(adj))-1
    internal = [((1 << x) | (1 << y), 1 << z, 0)
                for y, links in enumerate(adj)
                for x, z in permutations(links, 2)]

    @cache
    def match(a, b):
        if not a:
            return 0
        x = a & -a
        return max([match(a-x, b)] +
                   [1+match(a-x, b-(1 << j)) for j in adj[x.bit_length()-1]
                    if b >> j & 1])

    def column(side):
        wanted = sum(1 << i for i, s in enumerate(colors) if s == side)
        other = full ^ wanted
        steps = internal.copy()
        # At the bottom, the prescribed branch root lies just below vertex 0.
        if side == n % 2:
            steps.extend((1, 1 << j, 1) for j in adj[0])  # S
        else:
            steps.append((0, 1, 1))  # U
        # At the top, vertex n-1 itself is the prescribed branch root.
        top = 1 << (n-1)
        if side == 0:
            steps.append((top, 0, 2))  # S
        else:
            steps.extend((top | (1 << j), 0, 2) for j in adj[n-1])  # U

        @cache
        def best(p, used):
            v = -100
            if used == 3:
                v = ((p & wanted).bit_count() - (p & other).bit_count()
                     + match(p & other, wanted & ~p))
            for take, put, flag in steps:
                if used & flag or p & take != take or p & put:
                    continue
                v = max(v, best(p ^ take ^ put, used | flag))
            return v

        return best(full, 0)

    return 2*(column(0) + column(1)) - len(adj)


if __name__ == '__main__':
    for n, lower in [(3, 1), (4, 2)]:
        values = Counter(block(b) for b in product(range(2), repeat=n))
        if min(values) < lower:
            raise RuntimeError((n, values))
        print(n, sorted(values.items()))
