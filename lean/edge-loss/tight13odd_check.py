"""Play certificates and a separate all-jumps search for odd path lengths."""
from tight13_check import Board, exhaustive, fib


# Hubs 0 and 1, midpoint 2, first path vertex 3.  All sequences start with
# the hole at 2.  The first index is the number of withdrawals from 3.
BASE = {
    (1, 1, 1): "x02 320 u12 021",
    (1, 2, 1): "x02 120 y02 Uu1 320",
    (1, 2, 2): "x02 120 y02 Uu1 v1u 321 1uU",
    (1, 3, 1): "z02 120 x0z Yy0 z02 Uu1 320",
    (1, 3, 2): "z02 120 x02 Yy0 021 u12 Vv1 320",
    (1, 3, 3): "z02 120 x02 Yy0 Uu1 w1u Vv1 1uU 321",
    (2, 2, 2): "x02 120 y02 Uu1 320 v12 321",
    (2, 3, 1): "z02 120 x02 Yy0 321 u12 321",
    (2, 3, 2): "z02 Xx0 y0x 320 u12 0xX Vv1 320",
    (3, 3, 3): "z02 Xx0 y0x 320 w12 0xX Uu1 320 v12 321",
}


class Odd(Board):
    def before(self):
        m, n = map(len, self.roots)
        assert m - n in (0, 1)
        t2 = self.line[2] if len(self.line) > 2 else self.A[0]
        self.live = self.full - {t2}
        self.jump(2, self.line[1], t2)
        self.jump(self.roots[0][0], 0, 2)
        for i, root in enumerate(self.roots[1]):
            self.jump(root, 1, 0)
            if i + 1 < m:
                self.jump(self.roots[0][i + 1], 0, 1)
        h = int(1 in self.live)
        self.jump(2, h, 1 - h)
        for j in range(3, len(self.line), 2):
            self.jump(self.line[j], self.line[j - 1], self.line[j - 2])
        x = self.B[0] if len(self.core) >= 4 else next(
            v for v in self.core if v not in (self.B[0], self.A[0]))
        self.jump(x, self.A[0], self.line[-1])
        if len(self.core) >= 4:
            self.collapse(x)
        self.check(0)

    def after(self, k):
        m, n = map(len, self.roots)
        length = len(self.line) - 1
        r = m + n - 3*k - 3
        s = 1 if r <= 0 else max(2, r)
        d = (s - 1)*fib(length + 2) + 2
        w = (s - 1)*fib(length + 3) + 3
        pairs, singles = 2*d - w, 2*w - 3*d
        assert pairs >= 1 and singles >= 0
        deficit = max(0, w - d - len(self.A))
        residue = len(self.core) - d - deficit
        assert residue >= 1
        split_pairs = min(pairs, len(self.B) - (residue == 1))
        self.live = self.full - {2}
        counts = [0, 0, 0]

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
                source = min(self.live.intersection(group) - {c})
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

        def triples(h, keep):
            extra = self.roots[h][keep:]
            for i in range(0, len(extra), 3):
                u, v, w = extra[i:i+3]
                self.jump(self.leaves[u][0], u, h)
                self.jump(v, h, u)
                self.jump(self.leaves[w][0], w, h)
                self.jump(h, u, self.leaves[u][0])

        lo = [1 + (j - 1) % 3 for j in (m, n)]
        if r >= sum(lo):
            left = min((m - 1) // 3, k + 1)
            for h, blocks in enumerate((left, k + 1 - left)):
                keep = len(self.roots[h]) - 3*blocks
                assert keep >= 1
                for i, x in enumerate(self.roots[h][:keep]):
                    self.jump(x, h, 2)
                    if i == 0:
                        triples(h, keep)
                    fill(1)
                    self.jump(self.line[1], 2, h)
                    counts[2] += 1
        else:
            a, b = (0, 1) if lo[0] >= lo[1] else (1, 0)
            lookup = dict(zip("0123", [a, b, 2, self.line[1]]))
            for h, names in ((a, "xyz"), (b, "uvw")):
                for letter, root in zip(names, self.roots[h]):
                    lookup[letter] = root
                    lookup[letter.upper()] = self.leaves[root][0]
            waiting = {a, b}
            for move in BASE[s, lo[a], lo[b]].split():
                for h in list(waiting):
                    if h not in self.live:
                        triples(h, lo[h])
                        waiting.remove(h)
                if move[0] == "3":
                    fill(1)
                    counts[2] += 1
                self.jump(*(lookup[t] for t in move))
            assert not waiting
        for j in range(1, length + 1, 2):
            fill(j)
        assert counts == [pairs, singles, s]
        assert len(self.live.intersection(self.core)) == residue
        if residue >= 2:
            self.collapse(min(set(self.B) - self.live))
        self.check(k)


def replay():
    count = 0
    for m in range(1, 8):
        for n in range(1, m + 1):
            for k in range(-1, (m + n - 1)//3 + 1):
                r = m + n - 3*k - 3
                s = 1 if r <= 0 else max(2, r)
                for length in (1, 3, 5):
                    d = (s - 1)*fib(length + 2) + 2
                    w = (s - 1)*fib(length + 3) + 3
                    for size in sorted({d + 1, d + 2, w, w + 1}):
                        for ports in sorted({max(1, w + 1 - size), w - d, size - 1}):
                            Odd(m, n, length, size, ports, mixed=True).after(k)
                            if m - n <= 1:
                                Odd(m, n, length, size, ports, mixed=True, bridge=True).before()
                            count += 1
    print("prescribed plays:", count)


def small():
    count = nodes = 0
    for m, n, length, samples in [
        (1, 1, 1, [(4, 3), (5, 1), (5, 2), (6, 1)]),
        (1, 1, 3, [(7, 5), (8, 3), (8, 4), (9, 3)]),
        (2, 2, 1, [(4, 3), (5, 1), (5, 2), (6, 1)]),
        (3, 1, 1, [(4, 3), (5, 1), (5, 2), (6, 1)]),
        (3, 2, 1, [(4, 3), (5, 1), (5, 2), (6, 1)]),
        (3, 3, 1, [(6, 4), (7, 2), (7, 3), (8, 2)]),
    ]:
        for size, ports in samples:
            optimum, total = exhaustive(m, n, length, size, ports)
            p, q = fib(length + 2), fib(length + 3)
            cap = 1 + min((size - 3)//p, (size + ports - 4)//q)
            if cap == 1:
                cap = 0
            loss = max(-1, (m + n - 1 - cap)//3)
            assert optimum == 2*(m + n) + 2 + (length + 1)//2 - loss
            print((m, n, length, size, ports), "after:", optimum, "positions:", total)
            count += 1
            nodes += total
    print("all-move search:", count, "boards,", nodes, "positions")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    replay()
    small()
