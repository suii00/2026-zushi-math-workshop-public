"""Explicit local replays and shortest ordinary continuations for StretchCost.md."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product


def require(test):
    if not test:
        raise AssertionError


class Board:
    def __init__(self, n, taken):
        self.near = [set() for _ in range(n)]
        self.s = set(taken)
        self.count = 0

    def edge(self, a, b):
        require(a != b and a not in self.near[b])
        self.near[a].add(b)
        self.near[b].add(a)

    def arm(self, a, b, k):
        p = [a]
        for _ in range(2*k):
            q = len(self.near)
            self.near.append(set())
            self.s.add(q)
            self.edge(p[-1], q)
            p.append(q)
        self.edge(p[-1], b)
        return p + [b]

    def jump(self, x, y, z):
        require(x in self.near[y] and z in self.near[y])
        require(x in self.s and y in self.s and z not in self.s)
        self.s.difference_update((x, y))
        self.s.add(z)
        self.count += 1

    def independent(self):
        return all(self.s.isdisjoint(self.near[x]) for x in self.s)

    def shortest_continuation(self):
        # Direct breadth-first search with all graph triples, no arm strategy.
        moves = [((1 << x) | (1 << y), (1 << x) | (1 << y) | (1 << z))
                 for y, row in enumerate(self.near) for x, z in permutations(row, 2)]
        edges = [(1 << x) | (1 << y)
                 for y, row in enumerate(self.near) for x in row if x < y]
        front = {sum(1 << x for x in self.s)}
        distance = 0
        while front:
            if any(all(s & e != e for e in edges) for s in front):
                return distance
            front = {s ^ m for s in front for p, m in moves if s & m == p}
            distance += 1
        raise AssertionError


def add_group(board, a, b, i, c=None, j=None):
    before = board.s.copy()
    require(a not in before and board.independent())
    h = board.count
    p = board.arm(a, b, i)
    if c is not None:
        require(i <= j)
        q = board.arm(a, c, j)
    for t in range(2, 2*i+1, 2):
        board.jump(p[t], p[t-1], p[t-2])
    w = q[1] if c is not None else next(iter(board.near[a] & board.s), None)
    if w is not None:
        board.jump(w, a, p[1])
        if i >= 2:
            board.jump(p[1], p[2], p[3])
        if i >= 3:
            board.jump(p[4], p[3], p[2])
    if c is not None:
        for t in range(3, 2*j, 2):
            board.jump(q[t], q[t-1], q[t-2])
        if c in board.s:
            board.jump(c, q[2*j], q[2*j-1])
    old = set(range(p[1]))
    require(board.s & old <= before | (set() if c is not None else {a}))
    require(board.independent())
    require(board.count - h <= i + (j or 0) + min(i, 3))


def odd_load(vertices, edges, s):
    empty = set(range(vertices)) - s
    count = 0
    while empty:
        comp = {empty.pop()}
        while True:
            add = {a for a in empty if any(a in e and comp.intersection(e) for e in edges)}
            if not add:
                break
            comp.update(add)
            empty.difference_update(add)
        count += sum(bool(comp.intersection(e)) for e in edges) % 2
    return count


def mixed(n):
    cases = orientations = 0
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << n):
        s = {x for x in range(n) if mask >> x & 1}
        eligible = [e for e in pairs if not s.issuperset(e)]
        for mode in product(range(3), repeat=len(eligible)):  # absent, kept, expanded
            kept = [e for e, i in zip(eligible, mode) if i == 1]
            expanded = [e for e, i in zip(eligible, mode) if i == 2]
            best = n+1
            for choices in product(*[sorted(set(e)-s) for e in expanded]):
                arms = defaultdict(list)
                board = Board(n, s)
                for edge in kept:
                    board.edge(*edge)
                for t, ((u, v), a) in enumerate(zip(expanded, choices)):
                    arms[a].append((1 + (cases+t) % 4, u+v-a))
                for a, row in arms.items():
                    row.sort()
                    while len(row) >= 2:
                        j, c = row.pop()
                        i, b = row.pop()
                        add_group(board, a, b, i, c, j)
                for a, row in arms.items():
                    if row:
                        i, b = row[0]
                        add_group(board, a, b, i)
                best = min(best, sum(v % 2 for v in Counter(choices).values()))
                orientations += 1
            require(best == odd_load(n, expanded, s))
            cases += 1
    return cases, orientations


def once(k):
    # Replay after U(x,y), (b,a,x), with w adjacent to a and xy stretched.
    x, y, a, b, w = range(5)
    board = Board(5, (x, w))
    board.edge(x, a)
    board.edge(a, b)
    board.edge(a, w)
    p = board.arm(x, y, k)
    board.s.difference_update(p[2:-1:2])
    require(board.shortest_continuation() == min(k, 2))
    board.jump(x, p[1], p[2])
    if k >= 2:
        board.jump(p[3], p[2], p[1])
    require(board.independent())


def star(k):
    # One hole at the centre, neighbours 1 and 2, endpoint 3 of the long arm.
    board = Board(4, (1, 2, 3))
    board.edge(0, 1)
    board.edge(0, 2)
    board.arm(0, 3, k)
    require(board.shortest_continuation() == k + min(k, 3))


if __name__ == "__main__":
    for k in range(1, 33):
        once(k)
        star(k)
        for r, bit in product(range(5), range(2)):
            b = Board(r+2, range(2-bit, r+2))
            for w in range(2, r+2):
                b.edge(0, w)
            add_group(b, 0, 1, k)
    tests = 0
    for j in range(1, 17):
        for i in range(1, j+1):
            for mask in range(4):
                b = Board(3, (x+1 for x in range(2) if mask >> x & 1))
                add_group(b, 0, 1, i, 2, j)
                tests += 1
    print("shortest 32+32 single 320 pairs", tests)
    print("graphs and assignments", *mixed(4))
