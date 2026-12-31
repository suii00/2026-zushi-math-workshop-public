"""Direct play for Subdivide.md. Python 3.12, standard library only."""
from collections import deque
from functools import cache
from itertools import combinations


class Board:
    def __init__(self, n, edges):
        self.n = n
        self.full = (1 << n) - 1
        self.edges = edges
        adj = [[] for _ in range(n)]
        for a, b in edges:
            adj[a].append(b)
            adj[b].append(a)
        self.adj = adj
        self.hops = [(1 << a | 1 << b, 1 << c)
                     for b in range(n) for a in adj[b] for c in adj[b] if a != c]
        self.pairs = [1 << i | 1 << j for i, j in edges]

    def connected(self):
        seen = {0}
        todo = [0]
        while todo:
            for j in self.adj[todo.pop()]:
                if j not in seen:
                    seen.add(j)
                    todo.append(j)
        return len(seen) == self.n

    def invariants(self):
        neighbors = [sum(1 << j for j in row) for row in self.adj]

        @cache
        def stats(s):
            if not s:
                return 0, 0
            v = (s & -s).bit_length() - 1
            t = s ^ (1 << v)
            a, w = stats(t)
            return (max(a, 1 + stats(t & ~neighbors[v])[0]),
                    max([w] + [1 + stats(t ^ (1 << j))[1]
                               for j in self.adj[v] if t >> j & 1]))

        return stats(self.full), stats(self.full ^ 1)

    def cost(self, x=0, *, no_d=False, first_d_no_c=False):
        # The first prescribed D, when requested, is paid at initialisation.
        bit = 1 << x
        start = self.full ^ (bit if first_d_no_c else 0)
        todo = deque([(start, int(first_d_no_c))])
        done = set()
        while todo:
            s, h = todo.popleft()
            if s in done:
                continue
            done.add(s)
            if not any(s & e == e for e in self.pairs):
                return h
            if s & bit:
                if not no_d:
                    todo.append((s ^ bit, h + 1))
                for j in self.adj[x]:  # U or L
                    todo.append((s ^ bit ^ (1 << j), h + 1))
            elif not first_d_no_c:
                todo.appendleft((s | bit, h))
            for take, put in self.hops:
                if s & take == take and not s & put:
                    todo.append((s ^ take ^ put, h + 1))
        raise AssertionError("unreachable")

    def star(self, k, subdivide):
        # k copies, optional internal vertices, centre z, one extra leaf.
        z = k * (self.n + int(subdivide))
        edges = [(z, z + 1)]
        for i in range(k):
            x = i * self.n
            edges.extend((a + x, b + x) for a, b in self.edges)
            if subdivide:
                y = k * self.n + i
                edges.extend(((x, y), (y, z)))
            else:
                edges.append((x, z))
        return Board(z + 2, edges), z


def audit(n):
    counts = [0] * 7
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        g = Board(n, [e for i, e in enumerate(pairs) if mask >> i & 1])
        if not g.connected():
            continue
        counts[0] += 1
        (alpha, nu), (a, v) = g.invariants()
        tau, eps = n - alpha, alpha - a
        m = g.cost()
        d = m - tau
        twice = 1 if g.cost(no_d=True) == m == g.cost(first_d_no_c=True) else 2
        if not eps:
            counts[1] += 1
            counts[2] += twice == 2
            counts[3] += nu < tau == v + 1
            assert 12*d + 6*twice <= 7*tau
            assert 2*d + twice <= 2*tau - v - 1
            assert 26*d + 13*twice <= 7*(n+1)
            if v + 1 == tau:
                assert 2*d + twice <= tau
        if n > 4:
            continue
        for k in range(1, 4 if n <= 3 else 3):
            j, z = g.star(k, True)
            (aj, vj), _ = j.invariants()
            assert j.n - aj == k*(tau+eps) + 1 and vj == k*(v+1) + 1
            bound = k*m + (k*twice + 1)//2
            value = j.cost(z)
            assert value >= bound
            counts[4] += 1
            counts[5] += value == bound
            h, _ = g.star(k, False)
            (ah, vh), _ = h.invariants()
            assert h.n - ah == k*tau + 1 and vh == k*nu + 1
            for p in range(h.n):
                assert h.cost(p) >= (k - int(p < k*n))*m
                counts[6] += 1
    print(n, *counts)


if __name__ == "__main__":
    assert __debug__
    for order in range(2, 7):
        audit(order)
