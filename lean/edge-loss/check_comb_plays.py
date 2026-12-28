"""CombStars.md. Trace legal histories and replay the upper bounds."""
from collections import Counter
from itertools import combinations_with_replacement
from random import Random

from check_comb_stars import price, rules


class Star:
    def __init__(self, arms):
        self.n = 1
        self.e = []
        self.parts = []
        self.pairs = []
        self.sizes = []
        for teeth in arms:
            c = [0]
            m = [self.n]
            self.sizes.append(len(teeth))
            self.e.append((0, self.n))
            self.n += 1
            for k in teeth:
                c.append(self.n)
                self.e.append((m[-1], self.n))
                self.n += 1
                for _ in range(k):
                    self.e.append((c[-1], self.n))
                    self.n += 1
                m.append(self.n)
                self.e.append((c[-1], self.n))
                self.n += 1
            c.append(self.n)
            self.e.append((m[-1], self.n))
            self.n += 1
            self.parts.append((c, m))
        self.pairs = [1 << a | 1 << b for a, b in self.e]
        self.jumps = rules(self.n, self.e)

    def trace(self, hole):
        # Distinct (occupied set, multiset of jumps). All checks below
        # depend only on the multiset, the hole, and the terminal set.
        moves = self.jumps
        visited = set()

        def walk(s, hist):
            key = s, tuple(sorted(hist.items()))
            if key in visited:
                return 0
            visited.add(key)
            count, done = 0, True
            for a, b, c, take, put in moves:
                if s & (take | put) != take:
                    continue
                done = False
                more = hist.copy()
                more[a, b, c] += 1
                count += walk(s ^ take ^ put, more)
            if not done:
                return count
            assert not any((s & p) == p for p in self.pairs)
            self.check(hist, hole, s)
            return 1

        num = walk(((1 << self.n)-1) ^ (1 << hole), Counter())
        visited.clear()
        return num

    def check(self, h, hole, end):
        z = int(bool(hole))
        d = sum(v for (_, b, _), v in h.items() if not b)
        exp = special = main = other = up = down = refund = base = 0
        for c, m in self.parts:
            j = len(m)-1
            ini = m[0] <= hole <= c[-1]
            a = [h[c[i+1], v, c[i]] for i, v in enumerate(m)]
            b = [h[c[i], v, c[i+1]] for i, v in enumerate(m)]
            fill = [sum(v for (_, y, dest), v in h.items()
                        if y == c[i] and dest == m[i]) for i in range(j+1)]
            used = sum(v for (x, y, _), v in h.items() if not y and x == m[0])
            k = [sum(v for (_, y, _), v in h.items() if y == t) for t in c[1:]]
            w = sum(a+b+k)
            for i in range(j+1):
                assert a[i] <= b[i]+min(2, fill[i]+1)
                if i == j:
                    assert not k[i] and a[i]+b[i] <= 1+fill[i] and a[i] <= b[i]+1
                    continue
                delta = (hole == c[i+1])+((end >> c[i+1]) & 1)
                assert fill[i+1] <= k[i]
                assert a[i]+b[i]+fill[i+1] <= 1+fill[i]+k[i]
                assert a[i+1]+b[i]+1 == b[i+1]+a[i]+k[i]+delta
                if a[i] and not b[i] and not k[i]:
                    assert delta == 0
                if b[i] < a[i] or (0 < a[i] == b[i] and not fill[i]):
                    if a[i+1] == b[i+1]:
                        assert a[i+1]
            u = a[0]-b[0]
            up += max(u, 0)
            down += max(-u, 0)
            if u > 0 or (u == 0 and a[0] and not fill[0]):
                exp += 1
                refund += fill[0]
                assert w >= 2*j+1+(not u)
                base += j
            elif ini:
                special += 1
                if not (u < 0 or fill[0] > 0):
                    assert len(self.parts) == 1 and end & 1 and not a[0]
                    assert w+used >= j+1
                    return
            elif used:
                main += 1
            else:
                other += 1
                assert u < 0 or fill[0] > 0
                assert w >= j+2
            assert w+used >= j+1

        assert special <= z
        assert up <= min(2*exp, exp+refund)
        assert d+down <= z+up
        assert main <= d
        assert other+refund+special <= d+down
        assert len(self.parts) <= 4*exp+2*z
        assert sum(h.values()) >= sum(self.sizes)+len(self.parts)+base+other

    def replay(self, free):
        indices = sorted(range(len(self.parts)), key=lambda i: self.sizes[i])
        occupied = set(range(self.n))

        def jump(i, j, k):
            assert i in occupied and j in occupied and k not in occupied
            assert (i, j) in edges and (j, k) in edges
            occupied.difference_update([i, j])
            occupied.add(k)

        def simple(i):
            c, m = self.parts[i]
            for l in range(1, len(m)):
                jump(m[l], c[l], m[l-1])

        edges = set(self.e) | {(b, a) for a, b in self.e}
        if not free:
            occupied.remove(0)
        elif len(indices) in (1, 3):
            i = indices.pop()
            c, m = self.parts[i]
            occupied.remove(c[1])
            jump(0, m[0], c[1])
            simple(i)
        else:
            i, h = indices.pop(), indices.pop()
            c, m = self.parts[i]
            occupied.remove(c[-2])
            jump(c[-1], m[-1], c[-2])
            for l in range(len(m)-1, 0, -1):
                jump(m[l-1], c[l], m[l])
            jump(self.parts[h][1][0], 0, m[0])
            simple(h)

        n = len(indices)
        if n:
            b = min(range((n+3)//4, (n+2)//3+1),
                    key=lambda v: sum(self.sizes[i] for i in indices[:v])+max(0, n-3*v))
            expensive, rest = indices[:b], indices[b:]
            for cnt, i in enumerate(expensive):
                length = 3+(cnt < n-3*b)-(cnt < 3*b-n) if n > 1 else 1
                c, m = self.parts[i]
                if length == 4:
                    u, v = rest.pop(), rest.pop()
                    x, a = self.parts[u]
                    jump(x[1], a[0], 0)
                    jump(self.parts[v][1][0], 0, a[0])
                    simple(v)
                jump(c[1], m[0], 0)
                if length >= 2:
                    v = rest.pop()
                    jump(self.parts[v][1][0], 0, m[0])
                    simple(v)
                if length >= 3:
                    jump(c[2], m[1], c[1])
                    jump(c[1], m[0], 0)
                    if length == 3:
                        v = rest.pop()
                        jump(self.parts[v][1][0], 0, m[0])
                        simple(v)
                    else:
                        jump(0, a[0], x[1])
                        simple(u)
                first = 2 if length >= 3 else 1
                for l in range(first, len(m)):
                    jump(c[l+1], m[l], c[l])
                for l in range(first, len(m)):
                    jump(c[l]+1, c[l], m[l])
            assert not rest
        assert all(i not in occupied or j not in occupied for i, j in self.e)
        sizes = sorted(self.sizes)
        loss = self.n-len(occupied)-1-len(sizes)-sum(sizes)
        assert loss == price(sizes[:-2] if free else sizes)


def main():
    for p in range(1, 4):
        boards = count = 0
        for t in combinations_with_replacement(((1,), (2,), (1, 1), (1, 2),
                                                (2, 1), (1, 1, 1)), p):
            board = Star(t)
            if board.n > 16:
                continue
            boards += 1
            count += sum(board.trace(i) for i in range(board.n))
        print("histories", p, boards, count)
    rng = Random(393)
    cases = points = 0
    for p in range(1, 51):
        for _ in range(10):
            a = Star([[rng.randint(1, 4) for _ in range(rng.randint(1, 10))]
                      for _ in range(p)])
            for free in (True, False):
                a.replay(free)
                points = max(points, a.n)
                cases += 1
    print("replays", cases, points)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
