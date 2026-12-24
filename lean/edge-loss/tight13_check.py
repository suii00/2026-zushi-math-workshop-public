"""Independent replay of the prescribed moves, then all-move search on small boards."""
from functools import lru_cache
from itertools import permutations


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def costs(length, r):
    p, q = fib(length + 2), fib(length + 3)
    return r * p - q + 2, r * q - p - q + 3


class Board:
    # Vertices 0, 1 are the hubs. Vertex 2 is the midpoint d.
    def __init__(self, m, n, length, size, ports, mixed=False, bridge=False):
        self.neighbors = [set() for _ in range(3)]

        def add():
            self.neighbors.append(set())
            return len(self.neighbors) - 1

        def edge(u, v):
            self.neighbors[u].add(v)
            self.neighbors[v].add(u)

        if bridge:
            edge(0, 1)
        self.roots, self.leaves = [[], []], {}
        for h, count in enumerate((m, n)):
            edge(h, 2)
            for i in range(count):
                root = add()
                edge(root, h)
                self.roots[h].append(root)
                self.leaves[root] = []
                for _ in range(2 + ((i + h) % 3 if mixed else 0)):
                    x = add()
                    edge(root, x)
                    self.leaves[root].append(x)
        self.line = [2]
        for _ in range(length):
            x = add()
            edge(x, self.line[-1])
            self.line.append(x)
        self.core = [add() for _ in range(size)]
        self.A, self.B = self.core[:ports], self.core[ports:]
        for x in self.core:
            for y in self.core:
                if x < y:
                    edge(x, y)
        for x in self.A:
            edge(x, self.line[-1])
        self.full = set(range(len(self.neighbors)))

    def jump(self, u, v, w):
        assert u in self.neighbors[v] and w in self.neighbors[v] and u != w
        assert u in self.live and v in self.live and w not in self.live
        self.live.difference_update((u, v))
        self.live.add(w)

    def collapse(self, target):
        assert target in self.B and target not in self.live
        while len(self.live.intersection(self.core)) > 2:
            x, y = sorted(self.live.intersection(self.core))[:2]
            dest = min(set(self.core) - self.live - {target})
            self.jump(x, y, dest)
        x, y = self.live.intersection(self.core)
        self.jump(x, y, target)

    def check(self, k):
        assert all(self.neighbors[v].isdisjoint(self.live) for v in self.live)
        assert len(self.live) == sum(map(len, self.leaves.values())) + 2 + len(self.line) // 2 - k

    def before(self):
        self.live = self.full - {1}
        for i in range(len(self.roots[0])):
            for h in (0, 1):
                if i < len(self.roots[h]):
                    self.jump(self.roots[h][i], h, 1 - h)
        h = 0 if 0 in self.live else 1
        self.jump(2, h, 1 - h)
        for j in range(2, len(self.line), 2):
            self.jump(self.line[j], self.line[j - 1], self.line[j - 2])
        self.jump(1 - h, 2, h)
        x = self.B[0] if len(self.core) >= 4 else next(
            v for v in self.core if v not in (self.B[0], self.A[0]))
        self.jump(x, self.A[0], self.line[-1])
        if len(self.core) >= 4:
            self.collapse(x)
        self.check(0)

    def supplied(self, k):
        roots = [row.copy() for row in self.roots]
        m, n = map(len, roots)
        length = len(self.line) - 1
        r = max(2, m + n - 3 * k - 3)
        cost, weighted = costs(length, r)
        singles = 2 * weighted - 3 * cost
        pairs = 2 * cost - weighted
        assert r >= 2 and min(singles, pairs) >= 1
        deficit = max(0, weighted - cost - len(self.A))
        residue = len(self.core) - cost - deficit
        assert residue >= 1
        split_pairs = min(pairs, len(self.B) - (residue == 1))
        self.live = self.full - {2}
        counts = [0, 0]

        def port():
            if self.live.isdisjoint(self.A):
                x, y = sorted(self.live.intersection(self.B))[:2]
                self.jump(x, y, self.A[0])
            return min(self.live.intersection(self.A))

        def fill(j):
            if self.line[j] in self.live:
                return
            if j == length:
                c = port()
                group = self.B if counts[0] < split_pairs else self.A
                source = min((self.live.intersection(group)) - {c})
                self.jump(source, c, self.line[j])
                counts[0] += 1
            else:
                fill(j + 1)
                if j + 1 == length:
                    x = port()
                    counts[1] += 1
                else:
                    fill(j + 2)
                    x = self.line[j + 2]
                self.jump(x, self.line[j + 1], self.line[j])

        def triples(h, blocks):
            for _ in range(blocks):
                u, v, w = (roots[h].pop() for _ in range(3))
                self.jump(self.leaves[u][0], u, h)
                self.jump(v, h, u)
                self.jump(self.leaves[w][0], w, h)
                self.jump(h, u, self.leaves[u][0])

        def single(h):
            self.jump(roots[h].pop(), h, 2)
            fill(1)
            self.jump(self.line[1], 2, h)

        if k == -1:
            for h in (0, 1):
                while roots[h]:
                    single(h)
        elif m + n == 3*k + 4:
            a, b = (1, 0) if m % 3 == 1 else (0, 1)
            first_two = len(roots[a]) % 3 == 2
            self.jump(roots[a].pop(), a, 2)
            triples(a, len(roots[a]) // 3)
            fill(1)
            self.jump(self.line[1], 2, a)
            single(a)
            self.jump(roots[b].pop(), b, 2)
            triples(b, len(roots[b]) // 3)
            self.jump(a, 2, b)
            if first_two:
                self.jump(roots[b].pop(), b, 2)
            else:
                u = roots[a].pop()
                self.jump(self.leaves[u][0], u, a)
        else:
            first = int((m - 3) // 3 + (n - 1) // 3 < k)
            left = min(k, (len(roots[first]) - 3) // 3)
            for h, blocks, base in ((first, left, 3), (1 - first, k - left, 1)):
                assert len(roots[h]) >= 3 * blocks + base
                for _ in range(len(roots[h]) - 3 * blocks - base):
                    single(h)
                self.jump(roots[h].pop(), h, 2)
                triples(h, blocks)
                if h == first:
                    u, v = roots[h]
                    self.jump(self.leaves[u][0], u, h)
                    self.jump(v, h, u)
                    fill(1)
                    self.jump(self.line[1], 2, h)
                    self.jump(h, u, self.leaves[u][0])
        for j in range(2, length + 1, 2):
            fill(j)
        assert counts == [pairs, singles]
        assert len(self.live.intersection(self.core)) == residue
        if residue >= 2:
            self.collapse(min(set(self.B) - self.live))
        self.check(k)

    def baseline(self):
        # 0,1,2 denote a,b,d.  3,4 are t1,t2.
        # A triple is a jump, with uppercase letters denoting chosen leaves.
        starts = {
            (1, 1): "2 x02 120 432 021 u12",
            (1, 2): "2 x02 120 Uu1 v12 321",
            (1, 3): "0 120 Uu1 v1u Ww1 1uU 432 021 Xx0",
            (2, 2): "0 120 x02 Yy0 Uu1 v1u 021 432 1uU",
            (2, 3): "0 Xx0 y0x 120 0xX Uu1 v1u Ww1 432 1uU",
            (3, 3): "2 z02 Xx0 y0x 120 0xX Uu1 v1u Ww1 432 1uU",
        }
        order = sorted(range(2), key=lambda h: (len(self.roots[h]) - 1) % 3)
        sizes = tuple(1 + (len(self.roots[h]) - 1) % 3 for h in order)
        lookup = dict(zip("01234", order + self.line[:3]))
        for h, names in zip(order, ("xyz", "uvw")):
            for letter, root in zip(names, self.roots[h]):
                lookup[letter] = root
                lookup[letter.upper()] = self.leaves[root][0]
        hole, *moves = starts[sizes].split()
        self.live = self.full - {lookup[hole]}
        waiting = dict(zip(order, sizes))
        for move in moves:
            for h in list(waiting):
                if h not in self.live:
                    extra = self.roots[h][waiting.pop(h):]
                    for i in range(0, len(extra), 3):
                        u, v, w = extra[i:i+3]
                        self.jump(self.leaves[u][0], u, h)
                        self.jump(v, h, u)
                        self.jump(self.leaves[w][0], w, h)
                        self.jump(h, u, self.leaves[u][0])
            self.jump(*(lookup[x] for x in move))
        assert not waiting
        if sizes == (1, 2):
            line = self.line + [self.A[0]]
            for j in range(3, len(line), 2):
                self.jump(line[j], line[j - 1], line[j - 2])
            while len(self.live.intersection(self.core)) >= 2:
                x, y = sorted(self.live.intersection(self.core))[:2]
                self.jump(x, y, min(set(self.core) - self.live))
        else:
            for j in range(4, len(self.line), 2):
                self.jump(self.line[j], self.line[j - 1], self.line[j - 2])
            x = self.B[0] if len(self.core) >= 4 else next(
                v for v in self.core if v not in (self.B[0], self.A[0]))
            self.jump(x, self.A[0], self.line[-1])
            if len(self.core) >= 4:
                self.collapse(x)
        self.check((len(self.roots[0]) + len(self.roots[1]) - 1) // 3)


def exhaustive(m, n, length, size, ports):
    # All triples and all initial holes, no bound from the proof.
    board = Board(m, n, length, size, ports)
    full = (1 << len(board.full)) - 1
    moves = [(1 << x | 1 << y, 1 << z)
             for y, row in enumerate(board.neighbors) for x, z in permutations(row, 2)]
    # Collapse permutations of leaves in a branch, whole branches at a hub,
    # and vertices in each of A and B.  No symmetry between hubs is used.
    maps = []
    for roots in board.roots:
        table = []
        for bits in range(1 << (3 * len(roots))):
            parts = sorted(((bits >> (3*i)) & 1) +
                           2 * ((bits >> (3*i + 1)) & 3).bit_count()
                           for i in range(len(roots)))
            table.append(sum(((x & 1) + 2 * ((1 << (x // 2)) - 1)) << (3*i)
                             for i, x in enumerate(parts)))
        maps.append((roots[0], len(table) - 1, table))
    for group in (board.A, board.B):
        table = [(1 << bits.bit_count()) - 1 for bits in range(1 << len(group))]
        maps.append((group[0], len(table) - 1, table))

    def canonical(p):
        for shift, mask, table in maps:
            x = (p >> shift) & mask
            p ^= (table[x] ^ x) << shift
        return p

    @lru_cache(None)
    def solve(p):
        best = -1
        for uv, w in moves:
            if p & uv == uv and p & w == 0:
                best = max(best, solve(canonical((p ^ uv) | w)))
        return best if best >= 0 else p.bit_count()

    optimum = max(solve(canonical(full ^ (1 << i))) for i in board.full)
    nodes = solve.cache_info().currsize
    solve.cache_clear()
    return optimum, nodes


def replay():
    count = 0
    for m in range(1, 8):
        for n in range(1, m + 1):
            for length in (2, 4, 6):
                for size, ports in ((3, 1), (3, 2), (6, 5)):
                    Board(m, n, length, size, ports, mixed=True).baseline()
                    count += 1
            for k in range(-1, (m + n - 1) // 3):
                r = max(2, m + n - 3*k - 3)
                for length in (2, 4, 6):
                    d, w = costs(length, r)
                    for size in (d + 1, d + 2, w, w + 1):
                        for ports in sorted({max(1, w + 1 - size), w - d, size - 1}):
                            board = Board(m, n, length, size, ports, mixed=True)
                            board.supplied(k)
                            if m - n <= 1:
                                Board(m, n, length, size, ports, mixed=True, bridge=True).before()
                            count += 1
    print("prescribed plays:", count)


def small():
    count = nodes = 0
    # For s=2 the first case fails both tests. For s=3 it fails only M.
    # Next: failure of V alone, simultaneous equality, a sparse port set.
    for m, n, samples in [
        (1, 1, [(3, 2), (4, 1), (4, 2), (5, 1)]),
        (2, 2, [(3, 2), (4, 1), (4, 2), (5, 1)]),
        (3, 1, [(3, 2), (4, 1), (4, 2), (5, 1)]),
        (3, 2, [(3, 2), (4, 1), (4, 2), (5, 1)]),
        (3, 3, [(6, 5), (7, 3), (7, 4), (8, 3)]),
    ]:
        length = 2
        k = -1 if (m, n) == (1, 1) else 0
        d, w = costs(length, max(2, m + n - 3*k - 3))
        for size, ports in samples:
            optimum, total = exhaustive(m, n, length, size, ports)
            target = 2*(m + n) + 2 + length // 2
            assert (optimum >= target - k) == (size >= d + 1 and size + ports >= w + 1)
            p, q = fib(length + 2), fib(length + 3)
            capacity = min((size + q - 3) // p, (size + ports + p + q - 4) // q)
            if capacity < 2:
                capacity = 0
            loss = max(-1, (m + n - 1 - capacity) // 3)
            assert optimum == target - loss
            print((m, n, length, size, ports), "after:", optimum, "positions:", total)
            count += 1
            nodes += total
    print("all-move search:", count, "boards,", nodes, "positions")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    replay()
    small()
