"""Small exact certificates for dense supplies. Python 3.12, no optimization."""

from itertools import combinations, permutations, product
import sys

if not __debug__:
    raise RuntimeError("assertions required")


def subsets(items):
    items = list(items)
    for k in range(len(items) + 1):
        yield from map(set, combinations(items, k))


def fib(n):
    x, y = 0, 1
    for _ in range(n):
        x, y = y, x + y
    return x


class Board:
    def __init__(self, length, g, restricted, before):
        # Two leaves per branch. Numbers 1..length are path vertices.
        self.l = length
        self.a = "x" if length == 8 else "xyz"
        self.b = "u" if length == 8 else "uvw"
        self.path = list(map(str, range(1, length + 1)))
        edges = [("a", "d"), ("b", "d")] + list(zip(["d"] + self.path, self.path))
        if before:
            edges.append(("a", "b"))
        self.branches = []
        for h, names in (("a", self.a), ("b", self.b)):
            for root in names:
                self.branches.append((root, root.upper(), root + "'"))
                edges.extend((root, v) for v in (h, root.upper(), root + "'"))

        size, c = {4: (15, 8), 6: (33 + g, 19), 8: (40, 1)}[length]
        self.q = [f"q{i}" for i in range(size)]
        self.near = self.q[:c]
        self.far = self.q[c:-2]
        self.keep = self.q[-2:]
        self.bad = []
        if length == 8:
            # Actual degree of q0 is 10 or 30. Keep q38,q39 adjacent to it.
            self.bad = self.far[:29 if restricted else 9]
        elif restricted:
            self.bad = self.far[:2*g + 1]
        for x, y in combinations(self.q, 2):
            if [x, y] != self.keep and not (x in self.near and y in self.bad):
                edges.append((x, y))
        edges.extend((self.path[-1], x) for x in self.near)
        self.adj = {}
        for u, v in edges:
            self.adj.setdefault(u, set()).add(v)
            self.adj.setdefault(v, set()).add(u)
        seen = {self.q[0]}
        for _ in self.q:
            seen.update(set(self.q) & set().union(*(self.adj[v] for v in seen)))
        assert seen == set(self.q)
        assert all(not self.independent(t) for t in combinations(self.q, 3))
        assert self.independent(self.keep)
        if length != 8:
            # Every set of b vertices has a vertex seeing any other b-set.
            b = 2*g + 3
            p, q = fib(length + 2), fib(length + 3)
            assert size - 2 == 3*p - q + 2 + g
            assert size + c - 2 == 2*q - p + 3 + g
            assert c >= 2*b and len(self.bad) < b
            assert all(len(set(self.q) - self.adj[v]) < b for v in set(self.q) - set(self.bad))
        else:
            assert len((set(self.q) & self.adj["q0"])) == (10 if restricted else 30)
            assert size >= fib(length) + 4 and size + c >= fib(length + 1) + 5
            assert (size + 2*c + len(self.far) + 2 - len(self.bad) >= fib(length + 2) + 7
                    ) == (not restricted)
        self.hole = "b" if before else "d"
        self.live = set(self.adj) - {self.hole}
        self.moves = []

    def independent(self, points):
        return all(v not in self.adj[u] for u, v in combinations(points, 2))

    def jump(self, x, y, z):
        assert {x, y} <= self.live and z not in self.live, (x, y, z)
        assert {x, z} <= self.adj[y]
        self.live -= {x, y}
        self.live.add(z)
        self.moves.append((x, y, z))

    def play(self, words):
        for move in words.split():
            self.jump(*move)

    def finish(self, expected):
        assert self.independent(self.live) and len(self.live) == expected
        assert self.live.intersection(self.q) == set(self.keep)
        if "--plays" in sys.argv:
            print("hole", self.hole, "jumps", self.moves, "survivors", sorted(self.live))

    def baseline(self, before):
        if before:
            for x, u in zip(self.a, self.b):
                self.play(x + "ab " + u + "ba")
            self.play("dab 21d bda")
        elif self.l == 8:
            self.play("xad bda 21d adb ubd")
        else:
            self.play("zad Xxa yax bda axX Uub vbu Wwb 21d buU")
        for j in range(4, self.l + 1, 2):
            self.jump(str(j), str(j - 1), str(j - 2))
        partner = self.near[-1] if self.l != 8 else self.far[-1]
        self.jump(partner, self.near[0], str(self.l))
        hole = partner
        for x in self.bad:
            y = next(t for t in self.far if t in self.live and t not in self.bad)
            self.jump(x, y, hole)
            hole = y
        pool = set(self.q) - set(self.keep) - set(self.bad)
        if self.l == 8:
            pool.discard(self.near[0])
        self.jump(self.keep[0], min(self.live & pool), hole)
        while len(self.live & pool) > 2:
            x, y = sorted(self.live & pool)[:2]
            self.jump(x, y, min(pool - self.live))
        self.jump(*sorted(self.live & pool), self.keep[0])

    def improved(self):
        # Fixed landing lists for a full arm. q0 is an extra path site for length 8.
        loads = {4: "342431", 6: "3564265646531"}
        last = {4: "43424", 6: "65646536564265646", 8: "357864287868758786487868"}
        pool = set(self.q) - set(self.keep)
        if self.l == 8:
            pool.remove("q0")
            self.play("xad 1da ubd 321 1db")
        else:
            self.play("xad Yya zay 1da ayY ubd 321 1db vbd")

        def send(code):
            for j in map(int, code):
                if j <= self.l - 2:
                    self.jump(str(j + 2), str(j + 1), str(j))
                    continue
                if self.l == 8:
                    if "q0" not in self.live:
                        x = max(self.live & pool, key=lambda v: (v in self.bad, v))
                        y = min((self.live & pool) - set(self.bad) - {x})
                        self.jump(x, y, "q0")
                    if j == 7:
                        self.jump("q0", "8", "7")
                    else:
                        x = min((self.live & pool) - set(self.bad))
                        self.jump(x, "q0", "8")
                elif j == self.l:
                    self.jump(min(self.live.intersection(self.far)),
                              min(self.live.intersection(self.near)), str(j))
                else:
                    self.jump(min(self.live.intersection(self.near)), str(j + 1), str(j))

        if self.l != 8:
            send(loads[self.l])
            self.play("1db wbd")
        send(last[self.l][:-1])
        # Compress unneeded pegs before the final delivery.
        if self.l == 8:
            if "q0" not in self.live:
                x, y = sorted(self.live & pool)[:2]
                self.jump(x, y, "q0")
            while len(self.live & pool) > 1:
                self.jump(*sorted(self.live & pool)[:2], min(pool - self.live - set(self.bad)))
        else:
            far = set(self.far)
            while len(self.live & far) > 1:
                self.jump(*sorted(self.live & far)[:2], min(far - self.live))
        send(str(self.l))

    def upper(self):
        # S = Z W + occupied exterior weight. Scaled mass with half-price
        # bad vertices at lengths 4,6. At length 8 use the third test.
        weight = {v: 2*fib(self.l + 3 - j) for j, v in enumerate(self.path, 1)}
        weight.update({v: 1 if v in self.bad else 2 for v in self.q})
        if self.l == 8:
            weight = {v: fib(self.l + 5 - j) for j, v in enumerate(self.path, 1)}
            weight.update({v: 3 if v == "q0" else 1 if v in self.bad else 2 for v in self.q})
        z = weight["1"]
        exterior = set(weight)
        cap = 6*z + sum(weight.values())
        weight.update(a=2*z, b=2*z, d=z)

        def branch(s, tree):
            root, x, y = tree
            holes = (x not in s) + (y not in s)
            return 1 - (root in s) if not holes else -1 - holes + (root in s)

        by_vertex = {v: tree for tree in self.branches for v in tree}
        center = {"a", "b", "d"}

        def score(s):
            return 2*z + sum(weight.get(v, 0) for v in s) + z*sum(
                branch(s, tree) for tree in self.branches)

        # Every legal move. Enumerate the unaffected slots of its branches,
        # since all other nonlinear terms cancel.
        for y, row in self.adj.items():
            for x, w in permutations(row, 2):
                triple = {x, y, w}
                trees = {by_vertex[v] for v in triple if v in by_vertex}
                if not trees:
                    assert weight[x] + weight[y] >= weight[w]
                else:
                    for t in subsets(set().union(*trees) - triple):
                        assert score(t | {w}) <= score(t | {x, y})

        # Initial exterior hole: immediately after the first change to
        # the full trunk, one of d or a hub has been consumed. With an
        # initial trunk hole, test the position or all first moves.
        for x in set(self.adj) - exterior:
            s = set(self.adj) - {x}
            if score(s) > cap:
                assert x in self.a + self.b
                for y in self.adj[x]:
                    for v in self.adj[y] - {x}:
                        assert score((s - {v, y}) | {x}) <= cap
        for y, row in self.adj.items():
            for x, w in permutations(row, 2):
                if w in exterior and not {x, y} <= exterior:
                    assert score(set(self.adj) - {x, y}) <= cap

        # Local bounds imply W >= number of branches + 3*(trunk count - leaves).
        for tree in self.branches:
            for s in subsets(tree):
                if self.independent(s):
                    assert branch(s, tree) >= 1 + 3*(len(s) - 2)
        for s in subsets(center):
            if self.independent(s):
                assert 2*z + sum(weight[t] for t in s) >= 3*z*len(s)
        # Retain the cheapest core independent sets at each interface.
        best = {}
        for size in range(3):
            for t in combinations(self.q, size):
                if self.independent(t):
                    key = (size, not set(t).isdisjoint(self.near))
                    best[key] = min(best.get(key, cap), sum(weight[x] for x in t))
        bound = 0
        for s in subsets(self.path):
            if not self.independent(s):
                continue
            for (size, touches), w in best.items():
                if touches and self.path[-1] in s:
                    continue
                left = cap - w - sum(weight[t] for t in s)
                bases = len(self.branches)
                bound = max(bound, len(s) + size + 2*bases + (left - bases*z) // (3*z))
        return bound


if __name__ == "__main__":
    for length, g in ((4, 0), (6, 1), (6, 2), (8, 0)):
        for restricted in (False, True):
            old = Board(length, g, restricted, True)
            new = Board(length, g, restricted, False)
            initial = 2*len(old.branches) + 1 + length//2 + 2
            old.baseline(True)
            old.finish(initial)
            if restricted:
                new.baseline(False)
            else:
                new.improved()
            optimum = new.upper()
            new.finish(optimum)
            assert optimum == initial + (length == 8) - restricted
            label = "restricted" if restricted else "open"
            print(length, g, label, "before", initial, "after", optimum,
                  "moves", len(old.moves), len(new.moves))
