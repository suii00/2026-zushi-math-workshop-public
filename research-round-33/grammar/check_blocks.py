"""Finite tests for Blocks.md. A place (i,j,b,a) gains b at i and loses a at j."""
from functools import cache
from itertools import product
from math import gcd


class Blocked(Exception):
    pass


def parts(u, edges):
    rest = set(u)
    while rest:
        v = {rest.pop()}
        while True:
            nxt = {y for i, j, b, a in edges for x, y in ((i, j), (j, i))
                   if x in v and y in rest}
            if not nxt:
                break
            rest -= nxt
            v |= nxt
        yield frozenset(v)


class Board:
    def __init__(self, c, edges, s, cap):
        self.u = frozenset(range(len(c)))
        self.c, self.edges, self.s, self.cap = c, edges, s, cap
        self.rules, self.count, self.size, self.height = [], [], [], []
        self.letter = {}
        assert min(c) >= 1 and gcd(*c) == 1
        assert next(parts(self.u, edges)) == self.u
        for i, j, b, a in edges:
            assert i != j and min(a, b) >= 1 and b*c[i] == a*c[j]
        assert len(s) == len(cap) == len(edges)
        assert all(0 <= x <= m for x, m in zip(s, cap))
        self.append(None, (0,)*len(c), 0)
        for i in self.u:
            self.letter[i] = self.append(i, tuple(int(i == j) for j in range(len(c))), 1)

    def parameters(self):
        p, r = 1, 1
        for low in set(self.c):
            for v in parts((i for i in self.u if self.c[i] >= low), self.edges):
                p = max(p, min(self.c[i] for i in v)//gcd(*(self.c[i] for i in v)))
        todo = [self.u]
        while todo:
            v = todo.pop()
            split = self.split(v)
            if not split and len(v) < 3:
                continue
            if not split:
                r = max(r, max(self.c[i] for i in v)/min(self.c[i] for i in v))
            else:
                todo.extend(split[1])
        return p, r

    def append(self, rule, counts, height):
        self.rules.append(rule)
        self.count.append(counts)
        self.size.append(sum(counts))
        self.height.append(height)
        return len(self.rules)-1

    def join(self, x, y):
        if not x or not y:
            return x or y
        return self.append((x, y), tuple(a+b for a, b in zip(self.count[x], self.count[y])),
                           1 + max(self.height[x], self.height[y]))

    def repeat(self, x, m):
        out = 0
        while m:
            if m % 2:
                out = self.join(out, x)
            m //= 2
            if m:
                x = self.join(x, x)
        return out

    def segment(self, w, left, right):
        assert 0 <= left <= right <= self.size[w]
        if left == right:
            return 0
        if left == 0 and right == self.size[w]:
            return w
        x, y = self.rules[w]
        d = self.size[x]
        return self.join(self.segment(x, min(d, left), min(d, right)),
                         self.segment(y, max(0, left-d), max(0, right-d)))

    def after(self, w, i, k):
        if k == 0:
            return 0
        assert k <= self.count[w][i]
        offset = 0
        while w != self.letter[i]:
            a, b = self.rules[w]
            if self.count[a][i] >= k:
                w = a
            else:
                offset += self.size[a]
                k -= self.count[a][i]
                w = b
        return offset+1

    def pieces(self, w, i):
        def positions(x, off):
            if not self.count[x][i]:
                return
            if x == self.letter[i]:
                yield off
            else:
                a, b = self.rules[x]
                yield from positions(a, off)
                yield from positions(b, off+self.size[a])
        left = 0
        for right in positions(w, 0):
            yield self.segment(w, left, right)
            left = right+1
        yield self.segment(w, left, self.size[w])

    def balanced(self, pieces):
        while len(pieces) > 1:
            pieces = [self.join(x, y) for x, y in zip(pieces[::2], pieces[1::2])] + (
                [pieces[-1]] if len(pieces) % 2 else [])
        return pieces[0] if pieces else 0

    def split(self, v):
        for r in sorted(v, key=lambda i: self.c[i]):
            sides = list(parts(v-{r}, self.edges))
            if len(sides) >= 2:
                return r, [a | {r} for a in sides]

    def advance(self, v, s, z):
        out = list(s)
        for k, (i, j, b, a) in enumerate(self.edges):
            if i in v and j in v:
                out[k] += b*z[i]-a*z[j]
                if not 0 <= out[k] <= self.cap[k]:
                    raise Blocked
        return tuple(out)

    def make(self, v, s, z):
        self.advance(v, s, z)
        g = gcd(*(self.c[i] for i in v))
        c = {i: self.c[i]//g for i in v}
        blocks = []
        while True:
            m = {i: z[i]//c[i] for i in v}
            levels = sorted({0} | set(m.values()))
            gap = next(((y, y-x-1) for x, y in zip(levels, levels[1:]) if y-x > 1), None)
            if gap is None:
                break
            high, times = gap
            u = frozenset(i for i in v if m[i] >= high)
            w = self.balanced([self.period(a, s, g) for a in parts(u, self.edges)])
            blocks.append(self.repeat(w, times))
            step = {i: times*c[i] if i in u else 0 for i in v}
            s = self.advance(v, s, step)
            z = {i: z[i]-step[i] for i in v}
        blocks.append(self.core(v, s, z))
        return self.balanced(blocks)

    def period(self, v, s, denominator):
        g = gcd(*(self.c[i] for i in v))
        assert g % denominator == 0
        w = self.core(v, s, {i: self.c[i]//g for i in v})
        return self.repeat(w, g//denominator)

    def core(self, v, s, z):
        r = min(v, key=lambda i: self.c[i])
        near = {j for x, y, b, a in self.edges for i, j in ((x, y), (y, x))
                if i == r and j in v}
        if len(near) == 1:
            j = next(iter(near))
            a = v-{r}
            mult = gcd(*(self.c[i] for i in a))
            if all(z[i]*self.c[r] == z[r]*self.c[i] for i in v) and z[r] > 0:
                w = self.period(a, s, mult)
                w = self.repeat(w, z[j]*mult//self.c[j])
            else:
                w = self.make(a, s, {i: z[i] for i in a})
            left, k, pieces = 0, 0, []
            for _ in range(z[r]):
                allowed = z[j]-k
                for m, (x, y, b, a0) in enumerate(self.edges):
                    if x == j and y == r:
                        allowed = min(allowed, (self.cap[m]-s[m])//b)
                    if x == r and y == j:
                        allowed = min(allowed, s[m]//a0)
                s = self.advance({r, j}, s, {r: 0, j: allowed})
                s = self.advance({r, j}, s, {r: 1, j: 0})
                k += allowed
                cut = self.after(w, j, k)
                pieces.extend([self.segment(w, left, cut), self.letter[r]])
                left = cut
            self.advance({r, j}, s, {r: 0, j: z[j]-k})
            pieces.append(self.segment(w, left, self.size[w]))
            return self.balanced(pieces)
        split = self.split(v)
        if split:
            r, sub = split
            all_parts = []
            for a in sub:
                k = gcd(*(self.c[i] for i in a))
                mult = z[r]*k//self.c[r]
                if all(z[i] == mult*(self.c[i]//k) for i in a) and mult > 0:
                    w = self.repeat(self.core(a, s, {i: self.c[i]//k for i in a}), mult)
                else:
                    w = self.make(a, s, {i: z[i] for i in a})
                all_parts.append(list(self.pieces(w, r)))
                assert len(all_parts[-1]) == z[r]+1
            merged = []
            for k in range(z[r]+1):
                if k:
                    merged.append(self.letter[r])
                merged.extend(row[k] for row in all_parts)
            return self.balanced(merged)
        todo = z.copy()
        letters = []
        while any(todo.values()):
            for i in sorted(v):
                if todo[i]:
                    try:
                        s = self.advance(v, s, {j: int(j == i) for j in v})
                    except Blocked:
                        continue
                    letters.append(self.letter[i])
                    todo[i] -= 1
                    break
            else:
                raise Blocked
        return self.balanced(letters)

    def attempt(self, z):
        try:
            w = self.make(self.u, self.s, dict(enumerate(z)))
        except Blocked:
            return None
        assert self.count[w] == z
        # Recheck every prefix by signed minima and maxima per place.
        for t, (i, j, b, a) in enumerate(self.edges):
            @cache
            def summary(x):
                rule = self.rules[x]
                if isinstance(rule, tuple):
                    p, l, h = summary(rule[0])
                    q, m, n = summary(rule[1])
                    return p+q, min(l, p+m), max(h, p+n)
                d = b*(rule == i)-a*(rule == j)
                return d, min(d, 0), max(d, 0)
            d, lo, hi = summary(w)
            assert d == b*z[i]-a*z[j]
            assert 0 <= self.s[t]+lo <= self.s[t]+hi <= self.cap[t]
        return w


def brute(board, limit):
    z0 = (0,)*len(board.c)
    seen, todo = {z0}, [z0]
    for z in todo:
        for v in board.u:
            if z[v] >= limit:
                continue
            y = tuple(k+(i == v) for i, k in enumerate(z))
            if y in seen:
                continue
            if all(0 <= x+b*y[i]-a*y[j] <= c
                   for x, c, (i, j, b, a) in zip(board.s, board.cap, board.edges)):
                seen.add(y)
                todo.append(y)
    return seen


def small():
    total = yes = 0
    for shape in [[(0, 1), (2, 1)], [(0, 1), (1, 2), (2, 0)],
                  [(0, 1), (1, 2), (2, 0), (2, 3)]]:
        n = max(max(e) for e in shape) + 1
        for c in product((1, 2), repeat=n):
            if gcd(*c) > 1:
                continue
            edges = [(i, j, c[j], c[i]) for i, j in shape]
            cap = (2,)*len(edges)
            lim = 2 if n == 3 else 1
            for s in product(range(3), repeat=len(edges)):
                board = Board(c, edges, s, cap)
                possible = brute(board, lim)
                for z in product(range(lim+1), repeat=n):
                    w = board.attempt(z)
                    assert (w is not None) == (z in possible)
                    total += 1
                    yes += (w is not None)
    print("small", total, yes)


def tight(c, links):
    e, s, cap = [], [], []
    for i, j in links:
        g = gcd(c[i], c[j])
        b, a = c[j]//g, c[i]//g
        e.append((i, j, b, a))
        s.append(b-(i < j))
        cap.append(a+b-1)
    return Board(c, e, s, cap)


def windows():
    cases = windows_checked = 0
    for n in (3, 4, 5, 6):
        c = tuple(2**i * 3**(n-1-i) for i in range(n))
        # Add chords and antiparallel edges to the path.
        for style in range(3):
            links = [(i, i+1) for i in range(n-1)]
            if style:
                links.append((2, 0))
            if style == 2:
                links += [(1, 0), (n-1, n-2)]
            board = tight(c, links)
            assert board.attempt(c) is not None
            for v in (list(range(n)), list(range(1, n)), list(range(n-2))):
                if len(v) < 2:
                    continue
                q = gcd(*(c[i] for i in v))
                p = sum(c[i] for i in v)//q
                k = min(c[i] for i in v)//q
                amin = max(min(a, b) for i, j, b, a in board.edges if i in v and j in v)
                h = ((amin + 2*len(v))*p)//k
                if h >= p:
                    continue
                # Directly sort the event times t/c_i with ties broken by i.
                from fractions import Fraction
                seq = [i for t, i in sorted((Fraction(l, c[i]), i) for i in v
                                             for l in range(1, c[i]//q+1))]
                words = {tuple((seq+seq)[j:j+h]) for j in range(p)}
                assert len(words) == p
                windows_checked += p
            cases += 1
    print("tight", cases, windows_checked)


def examples():
    n = 90
    c = tuple(2**i for i in range(n))
    links = [(i, i+1) for i in range(n-1)] + [(2, 0), (40, 38)]
    board = tight(c, links)
    z = tuple(x*10**55 for x in c)
    w = board.attempt(z)
    assert board.size[w] == (2**n-1)*10**55
    print("chain", *board.parameters(), len(board.rules), board.height[w])
    c = (1, 2, 3, 5, 8, 13)
    edges = [(i, j, c[j], c[i]) for i, j in [(0, 1), (1, 2), (2, 0), (1, 3), (3, 4), (3, 5)]]
    unit = 10**60
    b = Board(c, edges, (unit,)*len(edges), (2*unit,)*len(edges))
    z = tuple(i*10**40*x + i+1 for i, x in enumerate(c))
    w = b.attempt(z)
    print("gaps", len(b.rules), b.height[w], sum(z) == b.size[w])
    v = 10**60
    d = tight((1, v, 1), [(0, 1), (1, 0), (1, 2)])
    w = d.attempt(d.c)
    print("leaf", *d.parameters(), len(d.rules), d.size[w] == v+2)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    small()
    windows()
    examples()
