"""Recheck the extensions of the high-loss boards of orders 8 and 9."""
from collections import Counter
from functools import cache
from itertools import permutations


BOARDS = [
    (8, "02 05 06 13 14 17 67"),
    (9, "02 03 04 15 16 17 18 48"),
    (9, "01 13 26 27 28 34 45 58"),
    (9, "03 04 07 16 17 25 26 28 58"),
    (9, "02 17 23 34 48 56 57 58"),
    (9, "01 12 23 37 45 46 47 48 68"),
    (9, "01 12 23 38 46 47 56 57 58"),
    (9, "01 12 23 35 45 46 47 48 67 68"),
]


@cache
def masks(n):
    # Bit p represents occupation p. Work on all 2**n occupations at once.
    full = (1 << (1 << n)) - 1
    return (full, [sum(1 << p for p in range(1 << n) if p >> v & 1)
                   for v in range(n)],
            [sum(1 << p for p in range(1 << n) if p.bit_count() == g)
             for g in range(n + 1)])


class Board:
    def __init__(self, n, edges):
        self.n = n
        self.adj = [set() for _ in range(n)]
        self.terminal, occupied, self.level = masks(n)
        for u, v in edges:
            self.adj[u].add(v)
            self.adj[v].add(u)
            self.terminal &= ~(occupied[u] & occupied[v])
        self.alpha = max(g for g, level in enumerate(self.level) if level & self.terminal)
        self.jumps = [(occupied[u] & occupied[v] & ~occupied[w],
                       (1 << w) - (1 << u) - (1 << v))
                      for v, ns in enumerate(self.adj) for u, w in permutations(ns, 2)]

    def loss(self, hole):
        layer = 1 << ((1 << self.n) - 1 - (1 << hole))
        for size in range(self.n - 1, 0, -1):
            if layer & self.terminal:
                return self.alpha - size
            nxt = 0
            for src, delta in self.jumps:
                hits = src & layer
                if hits:
                    nxt |= hits << delta if delta > 0 else hits >> -delta
            layer = nxt
        raise AssertionError("no terminal")


def check():
    def test(tag, n, h, edges):
        b = Board(n, edges)
        assert b.loss(h) <= 3
        counts[tag] += 1

    counts = Counter()
    for n, line in BOARDS:
        edges = [tuple(map(int, pair)) for pair in line.split()]
        g = Board(n, edges)
        high = {i for i in range(n) if g.loss(i) >= 3}
        counts["high"] += len(high)
        sites = [i for i in range(n) if g.adj[i] <= high]
        counts["sites"] += len(sites)
        for option in range(1, 1 << len(sites)):
            contacts = [v for j, v in enumerate(sites) if option >> j & 1]
            w, h = n, n + 1
            test("leaves", 11, w, edges + [(w, j) for j in contacts + list(range(h, 11))])
            base = edges + [(h, j) for j in contacts + [w]]
            for mask in range(1, 1 << n):
                more = base + [(w, j) for j in range(n) if mask >> j & 1]
                if n == 8:
                    test("ten", 10, h, more)
                    test("singleton", 11, h, more + [(w, 10)])
                else:
                    test("pair", 11, h, more)
    print(dict(sorted(counts.items())))
    assert counts == {"high": 10, "sites": 17, "leaves": 56,
                      "ten": 3825, "singleton": 3825, "pair": 20951}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
