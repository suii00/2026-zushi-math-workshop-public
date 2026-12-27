"""Exact finite-language comparison and short edge criterion for BranchReplace.md."""
from collections import deque
from functools import cache
from itertools import permutations


@cache
def trees(n):
    # Multisets of rooted subtrees, ordered first by size and then by index.
    def gen(left, previous):
        if left == 0:
            yield ()
            return
        for m in range(previous[0], left + 1):
            for j, sub in enumerate(trees(m)):
                if (m, j) >= previous:
                    for rest in gen(left - m, (m, j)):
                        yield (sub,) + rest

    return tuple(gen(n - 1, (1, 0)))


class Board:
    def __init__(self, tree):
        adj = []

        def visit(t):
            i = len(adj)
            adj.append([])
            for child in t:
                j = visit(child)
                adj[i].append(j)
                adj[j].append(i)
            return i

        visit(tree)
        self.n = n = len(adj)
        full = (1 << n) - 1
        self.start = frozenset({full})
        self.adj = adj
        self.jumps = [((1 << x) | (1 << y), (1 << x) | (1 << y) | (1 << z))
                      for y, near in enumerate(adj) for x, z in permutations(near, 2)]
        edges = [(1 << x) | (1 << y) for y, near in enumerate(adj) for x in near if x < y]
        self.independent = {p for p in range(full + 1) if not any(p & e == e for e in edges)}
        self.alpha = max(p.bit_count() for p in self.independent)
        self.t = self.alpha - max(p.bit_count() for p in self.independent if not p & 1)
        self.choices = {}

    def close(self, states):
        todo = list(states)
        done = set(states)
        while todo:
            s = todo.pop()
            for pair, mask in self.jumps:
                if s & mask == pair and s ^ mask not in done:
                    done.add(s ^ mask)
                    todo.append(s ^ mask)
        return frozenset(done)

    def step(self, states, op):
        if (states, op) in self.choices:
            return self.choices[states, op]
        if op in "CD":
            out = {s ^ 1 for s in states if (s & 1) == (op == "D")}
        else:
            out = {s ^ 1 ^ (1 << j) for s in states if s & 1
                   for j in self.adj[0] if (s >> j & 1) == (op == "U")}
        result = self.close(out)
        self.choices[states, op] = result
        return result

    def value(self, states, free):
        return max((self.n + 5 * (p.bit_count() - self.alpha)
                    for p in states & self.independent if free or not p & 1),
                   default=float("-inf"))

    def score(self, word, free):
        states = self.start
        for op in word:
            states = self.step(states, op)
        return self.value(states, free)


def compare(old, new):
    queue = deque([(old.start, new.start)])
    visited = set()
    penalty = 5 * (old.t == 1 and new.t == 0)
    while queue:
        a, b = queue.popleft()
        if not a or (a, b) in visited:
            continue
        visited.add((a, b))
        for free in (False, True):
            if old.value(a, free) + penalty > new.value(b, free):
                return False
        for op in "CDUL":
            c = old.step(a, op)
            if c:
                queue.append((c, new.step(b, op)))
    return True


def edge_criterion(t):
    return (t.score("D", False) >= 2 and t.score("U", False) >= -3
            and t.score("UC", True) >= 2)


def chain(k):
    t = ()
    for i in range(k, 0, -1):
        t = ((t,),) if i == 1 else ((), (t,))
    return ((), (t,))


def check():
    edge = Board(((),))
    for n in range(2, 11):
        hits = 0
        for t in trees(n):
            b = Board(t)
            ok = edge_criterion(b)
            assert ok == compare(edge, b)
            hits += ok
        print("edge", n, len(trees(n)), hits)
    old = Board(((), (), ((((), ()),),)))
    c = Board(chain(2))
    assert (old.n, c.n, old.score("DD", True), c.score("DD", True)) == (8, 9, 3, -1)
    tested = 0
    for n in range(1, 9):
        for t in trees(n):
            assert not compare(Board(t), c)
            tested += 1
    print("smaller trees", tested)
    for k in range(2, 5):
        b = Board(chain(k))
        assert b.score("D", True) == -2 * k - 2
        assert b.score("U", False) == b.score("UC", True) == b.n
        print("C", k, b.score("D", True), b.score("U", False), b.score("UC", True))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
