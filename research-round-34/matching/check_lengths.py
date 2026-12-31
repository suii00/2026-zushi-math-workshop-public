"""問題13。長さを変えた二本組・三本組と道の途中の開始を検査する。"""

from itertools import combinations, combinations_with_replacement, permutations, product


# (a,c) の下界。半整数を含むため、代数的な検査では二倍する。
TYPES = ((16, 6), (12, 12), (10, 20), (5, 32))
SIZES = (0, 5, 6, 9)


def check_bounds():
    assert min(a + c for a, c in TYPES) >= 22
    assert min(2*a + c for a, c in TYPES) >= 36
    count2 = count3 = 0
    for data in combinations_with_replacement(list(product(SIZES, TYPES)), 2):
        def pair(i, j):
            (s, (a, _)), (t, (_, c)) = i, j
            score = a + c + 4*t - 6*s
            if s and t:
                score = max(score, a + c + 4*t - s - 15)
            return score

        assert max(pair(*p) for p in permutations(data)) >= 22
        count2 += 1
    for data in combinations_with_replacement(list(product(SIZES, TYPES)), 3):
        orders = list(permutations(data))
        if not any(n for n, _ in data):
            a = max(i[0] + j[1] + k[0] for (_, i), (_, j), (_, k) in orders) - 26
            c = max(i[1] + j[1] + k[0] for (_, i), (_, j), (_, k) in orders) - 16
            assert any(a >= x and c >= y for x, y in TYPES[1:3])
        else:
            a = max(i[0] + j[1] + k[0] - s + 4*t - (r + 15 if r else 0)
                    for (s, i), (t, j), (r, k) in orders if t) - 26
            c = max(j[1] + 4*t for t, j in data) + 6
            assert a >= 5 and c >= 32
        count3 += 1

    count_root = 0
    for s, t in combinations_with_replacement(range(25), 2):
        for (a, c), (b, d) in product(TYPES, repeat=2):
            direct = a + d + 4*t - 6*s
            alt = a + d + 4*t - s
            if s >= 2 or (s <= 1 and t >= 5):
                # 黒根から U。長い側に少なくとも二点が要る。
                score = max(alt, b + c + 4*s - t if s >= 2 else alt) - 28
            else:
                score = max(direct, b + c + 4*s - 6*t) - 18
            assert score > -2
            if s >= 3:
                score = max(alt, b + c + 4*s - t) - 27
            else:
                score = max(direct, b + c + 4*s - 6*t if s or t == 0 else direct) - 12
            assert score >= 0
            count_root += 1
    print("bounds", count2, count3, count_root)


class Board:
    """末端の各元の黒点を葉とした局所盤。中央は 0。"""

    def __init__(self, lengths, mode):
        self.adj = [set()]
        self.black = set() if mode == "white" else {0}
        if mode == "Q":
            self.add(0)  # 仮の入口 1
        self.sides = []
        self.lengths = lengths
        for n in lengths:
            w = [0 if mode == "white" else self.add(0)]
            b = []
            for _ in range(n + 1):
                b.append(self.add(w[-1]))
                self.black.add(b[-1])
                w.append(self.add(b[-1]))
            self.sides.append((w, b))
        self.full = set(range(len(self.adj)))
        self.pegs = self.full.copy()
        self.cost = 0
        self.own = {}
        if mode in ("P", "Q"):
            self.pegs.remove(int(mode == "Q"))

    def add(self, u):
        v = len(self.adj)
        self.adj[u].add(v)
        self.adj.append({u})
        return v

    def start(self, second=None):
        self.pegs.remove(0)
        if second is not None:
            assert second in self.adj[0]
            self.pegs.remove(second)
        self.cost += 1

    def jump(self, x, y, z):
        assert x != z and x in self.adj[y] and z in self.adj[y]
        assert x in self.pegs and y in self.pegs and z not in self.pegs
        self.pegs.remove(x)
        self.pegs.remove(y)
        self.pegs.add(z)
        self.cost += 1

    def side(self, i, mode, start=0):
        w, b = self.sides[i]
        if mode == "Q":
            for k in range(len(b)):
                self.jump(w[k+1], b[k], w[k])
            return
        for k in range(start, len(b)-1):
            self.jump(b[k+1], w[k+1], b[k])
            if mode == "H":
                self.own[b[k]] = w[k]
            else:
                self.jump(w[k], b[k], w[k+1])
        assert b[-1] not in self.pegs

    def pair(self, mode, use_h, triple=False):
        w, b = self.sides[0]
        z, y = self.sides[1]
        if mode == "Q":
            self.jump(z[0], 0, 1)
        self.jump(b[0], w[0], 0)
        self.jump(1 if mode == "Q" else z[0], 0, w[0])
        if triple:
            u, v = self.sides[2]
            self.jump(v[0], u[0], 0)
            self.jump(w[0], 0, u[0])
            self.side(0, "H")
            w, b = u, v
        self.side(1, "Q")
        i = 2 if triple else 0
        if use_h:
            self.jump(b[1], w[1], b[0])
            self.jump(b[0], w[0], 0)
            self.jump(z[0], 0, w[0])
            self.side(i, "H", 1)
        else:
            self.side(i, "R")
        assert 0 not in self.pegs
        s, t = self.lengths[i], self.lengths[1]
        target = 7 + 8 + 3 + 2*t - 10
        target -= (s + 15)/2 if use_h else 3*s
        if triple:
            target += 8 - self.lengths[0]/2 - 10
        if mode == "Q":
            target -= 5
        self.finish(target)

    def middle(self, mode, use_h):
        w, b = self.sides[0]
        z, y = self.sides[1]
        s, t = self.lengths
        if mode == "black":
            if use_h:
                self.start(z[0])
                self.side(1, "Q")
                self.jump(b[0], w[0], 0)
                self.jump(0, z[0], y[0])
                self.jump(z[1], y[0], z[0])
                self.side(0, "H")
                target = -14 + 11 + 2*t - s/2
            else:
                self.start()
                self.jump(b[0], w[0], 0)
                self.jump(z[0], 0, w[0])
                self.side(0, "R")
                self.side(1, "Q")
                target = -9 + 11 + 2*t - 3*s
            assert 0 not in self.pegs
        else:
            self.start(b[0])
            self.side(1, "Q")
            if use_h:
                self.jump(b[1], w[1], b[0])
                self.jump(0, b[0], w[1])
                self.jump(b[2], w[2], b[1])
                self.jump(b[1], w[1], b[0])
                self.own[b[0]] = 0
                self.side(0, "H", 2)
                target = -13.5 + 11 + 2*t - s/2
            else:
                self.side(0, "R")
                target = -6 + 11 + 2*t - 3*s
        self.finish(target + 1)

    def finish(self, target):
        assert self.black & self.pegs == set(self.own)
        assert all(self.adj[v].isdisjoint(self.pegs) for v in self.own)
        assert len(self.own) == len(set(self.own.values()))
        assert 7*len(self.black) + len(self.sides) - 5*(self.cost + len(self.own)/2) == target
        order = list(self.own)
        if not order:
            return
        edges = list(combinations(order, 2))
        saved, cost = self.pegs.copy(), self.cost
        for extra in (edges, edges[::3], edges[1::5], list(zip(order, reversed(order)))[:len(order)//2]):
            for u, v in extra:
                self.adj[u].add(v)
                self.adj[v].add(u)
            self.pegs, self.cost = saved.copy(), cost
            self.repair(extra)
            assert 2*(self.cost-cost) <= len(order)
            assert all(self.adj[v].isdisjoint(self.pegs) for v in self.pegs)
            for u, v in extra:
                self.adj[u].remove(v)
                self.adj[v].remove(u)

    def repair(self, extra):
        free = set(self.own)
        matching = []
        for u, v in extra:
            if u in free and v in free:
                matching.append((u, v))
                free.difference_update((u, v))

        def chain(v):
            path = [v]
            while (self.adj[self.own[v]] & free) - {v}:
                v, = (self.adj[self.own[v]] & free) - {v}
                path.append(v)
            return path

        for u, v in matching:
            path = min(chain(u), chain(v), key=len)
            prev = v if path[0] == u else u
            for z in path:
                self.jump(prev, z, self.own[z])
                prev = self.own[z]


def main():
    check_bounds()
    pairs = triples = roots = 0
    for s, t in product(SIZES, repeat=2):
        for mode in ("P", "Q"):
            for use_h in ([False, True] if s and t else [False]):
                Board([s, t], mode).pair(mode, use_h)
                pairs += 1
        for r in SIZES:
            for use_h in ([False, True] if r and t else [False]):
                Board([s, t, r], "P").pair("P", use_h, triple=True)
                triples += 1
    for s, t in product(range(13), repeat=2):
        for mode in ("black", "white"):
            Board([s, t], mode).middle(mode, False)
            roots += 1
            if (mode == "black" and t >= 2) or (mode == "white" and s >= 3 and t >= 1):
                Board([s, t], mode).middle(mode, True)
                roots += 1
    print("sequences", pairs, triples, roots)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
