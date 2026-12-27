"""Classification and reverse multi-source search for RankFourAll.md."""

from collections import Counter, deque
from itertools import combinations

from check_rank_four_inside_small import Board
from check_rank_three_small import canonical, graphs
from check_two_theta_small import noncactus


def examples(limit):
    # Delete one edge of a cycle to obtain a connected graph of rank three.
    seen = set()
    for n, edges in graphs(limit):
        if len(edges) != n+2:
            continue
        links = set(edges)
        for pair in combinations(range(n), 2):
            if pair in links:
                continue
            full = edges+[pair]
            key = n, canonical(n, full)
            if key not in seen:
                seen.add(key)
                yield n, full


class Graph:
    def __init__(self, n, edges):
        self.n, self.edges = n, edges
        self.vertices = set(range(n))
        self.adj = [set() for _ in range(n)]
        for u, v in edges:
            self.adj[u].add(v)
            self.adj[v].add(u)
        assert sum(map(len, self.adj)) == 2*len(edges) == 2*(n+3)
        assert len(self.parts(self.vertices)) == 1
        self.full = (1 << n)-1
        links = [(1 << u) | (1 << v) for u, v in edges]
        self.ends = [s for s in range(self.full+1) if all(s & e != e for e in links)]
        self.alpha = max(s.bit_count() for s in self.ends)
        # Reverse a jump: find an occupied end c, an empty middle b
        # and an empty start a. A jump leading to this position is valid.
        moves = [(1 << c, (1 << b) | (1 << a))
                 for c in range(n) for b in self.adj[c] for a in self.adj[b]-{c}]
        self.previous = [[s ^ end ^ pair for end, pair in moves if s & end and not s & pair]
                         for s in range(self.full+1)]

    def cost(self, root):
        queue = deque(self.ends)
        dist = [10**9]*(self.full+1)
        for s in self.ends:
            dist[s] = 0
        r = 1 << root
        paid = [r]+[r | (1 << v) for v in self.adj[root]]
        while queue:
            s = queue.popleft()
            if s == self.full:
                return dist[s]
            for t in self.previous[s]:
                if dist[t] > dist[s]+1:
                    dist[t] = dist[s]+1
                    queue.append(t)
            if s & r:  # undo C
                t = s ^ r
                if dist[t] > dist[s]:
                    dist[t] = dist[s]
                    queue.appendleft(t)
            else:      # undo D, U or L, according to the other end
                for move in paid:
                    t = s ^ move
                    if dist[t] > dist[s]+1:
                        dist[t] = dist[s]+1
                        queue.append(t)
        raise AssertionError

    def parts(self, vertices):
        left = set(vertices)
        out = []
        while left:
            v = left.pop()
            seen, todo = {v}, [v]
            while todo:
                u = todo.pop()
                for w in self.adj[u] & left:
                    left.remove(w)
                    seen.add(w)
                    todo.append(w)
            out.append(seen)
        return out

    def entries(self):
        # Each pruned vertex has a unique next vertex towards the core.
        core, deleted = set(self.vertices), []
        while True:
            leaf = next((v for v in core if len(self.adj[v] & core) < 2), None)
            if leaf is None:
                break
            parent, = self.adj[leaf] & core
            deleted.append((leaf, parent))
            core.remove(leaf)
        assert core and len(self.parts(core)) == 1
        entry = {k: k for k in core}
        for v, parent in reversed(deleted):
            entry[v] = entry[parent]
        return entry

    def rank(self, vertices):
        return sum(len(self.adj[u] & vertices) for u in vertices)//2-len(vertices)+1

    def cactus(self, vertices):
        return not noncactus(self.n, [(a, b) for a, b in self.edges
                                     if a in vertices and b in vertices])

    def mandatory(self, vertices):
        mask = sum(1 << i for i in vertices)
        sets = [s for s in self.ends if not s & ~mask]
        size = max(s.bit_count() for s in sets)
        fixed = mask
        for s in sets:
            if s.bit_count() == size:
                fixed &= s
        return {x for x in vertices if fixed >> x & 1}

    def kind(self, p):
        groups = self.parts(self.vertices-{p})
        assert sum(self.rank(h)+len(h & self.adj[p])-1 for h in groups) == 4
        hard = [h for h in groups if not self.cactus(h)]
        if not hard:
            return "cactus forest"
        if len(hard) > 1:
            assert len(hard) == 2
            assert all(self.rank(h) == 2 and len(h & self.adj[p]) == 1 for h in hard)
            return "two theta at p"
        h, = hard
        rank = self.rank(h)
        contacts = h & self.adj[p]
        count = len(contacts)
        rest = self.vertices-h
        assert rank in (2, 3) and self.rank(rest)+rank+count-1 == 4
        if count == 1:
            if self.cactus(rest):
                return "cactus bridge"
            assert rank == self.rank(rest) == 2
            return "theta bridge"
        if rank == 2:
            assert count in (2, 3) and self.cactus(rest)
            return f"theta contacts {count}"
        assert count == 2 and self.rank(rest) == 0
        if not contacts <= self.mandatory(h):
            return "optional"
        if any(len(self.parts(h-{q})) != 1 for q in contacts):
            return "cut"
        degree = sorted(len(self.adj[q] & h) for q in contacts)
        if any(self.cactus(h-{q}) for q in contacts):
            return "contact set"
        assert degree[1] <= 2
        if degree == [1, 1]:
            return "leaf twins" if len(set.union(*(self.adj[q] & h for q in contacts))) == 1 else "leaf parents"
        if degree == [1, 2]:
            return "mixed"
        assert degree == [2, 2]
        r = self.parts(h-contacts)
        if len(r) == 1:
            assert self.rank(r[0]) == 1
            return "cycle"
        assert len(r) == 2 and sum(self.rank(s) for s in r) == 2
        assert all(len(self.adj[q] & s) == 1 for q in contacts for s in r)
        return "split"


def special():
    # Every case has one further leaf past the entry p as the designated root.
    diamond = [(a, b) for a, b in combinations(range(4), 2) if (a, b) != (2, 3)]
    theta = [(a, b) for a in (0, 1) for b in (2, 3, 4)]
    tetrahedron = list(combinations(range(4), 2))
    two = diamond+[(a+4, b+4) for a, b in diamond]
    yield 10, two+[(0, 8), (4, 8), (8, 9)]
    yield 9, two+[(0, 4), (0, 8)]
    for y in (0, 1):
        yield 8, tetrahedron+[(0, 4), (y, 5), (4, 6), (5, 6), (6, 7)]
    yield 11, theta+[(5, 6), (0, 7), (0, 8), (5, 7), (5, 8),
                    (7, 9), (8, 9), (9, 10)]


def check():
    orders, excess, core, outside = Counter(), Counter(), Counter(), Counter()
    for n, edges in examples(9):
        board = Graph(n, edges)
        entry = board.entries()
        labels = {p: board.kind(p) for p in set(entry.values())}
        for x, p in entry.items():
            d = board.cost(x)+board.alpha-n
            assert 5*d <= n
            excess[d] += 1
            (core if x == p else outside)[labels[p]] += 1
        orders[n] += 1
    print("graphs", sorted(orders.items()), "roots", excess.total(), "by d", sorted(excess.items()))
    print("core", core.total(), sorted(core.items()))
    print("outside", outside.total(), sorted(outside.items()))
    other = Counter()
    for n, links in special():
        board = Graph(n, links)
        p = board.entries()[n-1]
        assert p != n-1
        m = board.cost(n-1)
        assert 5*(m+board.alpha-n) <= n and Board(n, links, n-1).exact() == m
        other[board.kind(p)] += 1
    print("supplement", sorted(other.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
