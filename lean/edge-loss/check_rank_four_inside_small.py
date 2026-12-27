"""Independent small-board tests of RankFourInside.md."""

from collections import Counter, deque
from itertools import combinations, permutations, product

from check_rank_three_small import canonical, graphs


class Board:
    def __init__(self, n, edges, root):
        self.n, self.edges, self.root = n, edges, root
        self.adj = [set() for _ in range(n)]
        for a, b in edges:
            self.adj[a].add(b)
            self.adj[b].add(a)
        self.full = (1 << n)-1
        masks = [(1 << a) | (1 << b) for a, b in edges]
        self.independent = {s for s in range(1 << n) if all(s & e != e for e in masks)}
        self.alpha = max(s.bit_count() for s in self.independent)
        self.t = self.alpha - max(s.bit_count() for s in self.independent if not s >> root & 1)
        self.jumps = [(a, b, c) for b, row in enumerate(self.adj) for a, c in permutations(row, 2)]

    def ordinary(self, s):
        for a, b, c in self.jumps:
            if s >> a & 1 and s >> b & 1 and not s >> c & 1:
                yield s ^ (1 << a) ^ (1 << b) ^ (1 << c), (a, b, c)

    def exact(self):
        queue = deque([self.full])
        dist = {self.full: 0}
        x = self.root
        while queue:
            s = queue.popleft()
            if s in self.independent:
                return dist[s]
            moves = [(t, 1) for t, _ in self.ordinary(s)]
            if s >> x & 1:
                t = s ^ (1 << x)
                moves.append((t, 1))
                for a in self.adj[x]:  # U if occupied, L if vacant
                    moves.append((t ^ (1 << a), 1))
            else:
                moves.append((s | (1 << x), 0))
            for t, fee in moves:
                if dist.get(t, self.n+1) > dist[s]+fee:
                    dist[t] = dist[s]+fee
                    (queue.append if fee else queue.appendleft)(t)
        raise AssertionError

    def trace(self, word, empty):
        queue = deque([(self.full, "", [])])
        seen = set()
        x = self.root
        while queue:
            s, used, seq = queue.popleft()
            if (s, used) in seen:
                continue
            seen.add((s, used))
            if used == word and s in self.independent and not (empty and s >> x & 1):
                return seq, self.n+5*(s.bit_count()-self.alpha)
            for t, jump in self.ordinary(s):
                queue.append((t, used, seq+[jump]))
            if not s >> x & 1:
                continue
            if word.startswith(used+"D"):
                queue.append((s ^ (1 << x), used+"D", seq+[(x,)]))
            if word.startswith(used+"U"):
                for a in self.adj[x]:
                    if s >> a & 1:
                        queue.append((s ^ (1 << x) ^ (1 << a), used+"U", seq+[(x, a)]))
        return None


def core(n, edges):
    old = set(range(n))
    while True:
        new = {v for v in old if sum(v in e and set(e) <= old for e in edges) >= 2}
        if old == new:
            return new
        old = new


def rank_four():
    for n, edges in graphs(7):
        if len(edges) != n+2:
            continue
        for e in combinations(range(n), 2):
            if e in edges:
                continue
            yield n, edges+[e]


def small():
    seen, excess = set(), Counter()
    for n, edges in rank_four():
        key = n, canonical(n, edges)
        if key in seen:
            continue
        seen.add(key)
        for x in core(n, edges):
            board = Board(n, edges, x)
            d = board.exact()+board.alpha-n
            assert 5*d <= n
            excess[d] += 1
    print("rank four", len(seen), "core roots", excess.total(), sorted(excess.items()))


def replay(parent, left, right):
    p, (first, a) = parent
    q, (second, b) = left
    r, (third, c) = right
    n = p.n+q.n+r.n
    x, y, z = p.root, p.n+q.root, p.n+q.n+r.root
    edges = {(x, y), (x, z)}
    for board, shift in ((p, 0), (q, p.n), (r, p.n+q.n)):
        edges.update((i+shift, j+shift) for i, j in board.edges)

    def edge(i, j):
        return (i, j) in edges or (j, i) in edges

    second = [tuple(i+p.n for i in mv) for mv in second]
    third = [tuple(i+p.n+q.n for i in mv) for mv in third]
    assert first[0] == (x,) and second[0] == (y,) and third[0][0] == z
    t = second.index((y,), 1)
    seq = ([(x, y)] + second[1:t] + [(third[0][1], z, x), (x, y)]
           + second[t+1:] + third[1:] + first[1:])
    occupied = set(range(n))
    for mv in seq:
        if len(mv) == 1:
            assert mv[0] == x and x in occupied
            occupied.remove(x)
        else:
            i, j, *landing = mv
            assert i in occupied and j in occupied and edge(i, j)
            if landing:
                k, = landing
                assert edge(j, k) and k not in occupied
                occupied.add(k)
            else:
                assert i == x
            occupied.difference_update((i, j))
    assert x not in occupied and all(not occupied.issuperset(e) for e in edges)
    delta = p.t * max(q.t, r.t)
    alpha = p.alpha+q.alpha+r.alpha-delta
    assert n-5*(len(seq)+alpha-n) == a+b+c+10+5*delta


def combinations_of_words():
    parents, left, right = [], [], []
    for n, edges in [(1, []), *graphs(5)]:
        rank = len(edges)-n+1
        if not ((rank == 0 and n <= 4) or rank == 2):
            continue
        for root in range(n):
            board = Board(n, edges, root)
            for word, target in ((("D", parents), ("DD", parents)) if rank == 0 else
                                 (("DD", left), ("U", right))):
                proof = board.trace(word, rank == 0)
                if proof:
                    target.append((board, proof))
    for triple in product(parents, left, right):
        replay(*triple)
    print("interleave", len(parents), len(left), len(right),
          "traces", len(parents)*len(left)*len(right))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    small()
    combinations_of_words()
