"""Reference implementation of General.md using exact integers and fractions.

A place is (producer, consumer, produced, consumed, start, capacity).
The capacity None means infinity. solve() returns None if infeasible,
or (terms, root) for an ordinary straight-line program reachable from root.
"""
from fractions import Fraction
from math import gcd, lcm


class Impossible(Exception):
    pass


def require(test):
    if not test:
        raise Impossible


def inside(edges, group):
    return tuple(e for e in edges if e[0] in group and e[1] in group)


def components(group, edges, *, directed):
    """SCCs in topological order, or ordinary connected components."""
    reach = {i: {i} for i in group}
    for i, j, *_ in edges:
        reach[i].add(j)
        if not directed:
            reach[j].add(i)
    for k in sorted(group):
        for i in group:
            if k in reach[i]:
                reach[i].update(reach[k])
    # A component precedes all its proper successors by decreasing reach size.
    left = set(group)
    result = []
    while left:
        i = min(left, key=lambda j: (-len(reach[j]), j))
        part = frozenset(j for j in reach[i] if i in reach[j])
        assert part <= left
        left.difference_update(part)
        result.append(part)
    return result


def min_counts(c, places, target):
    """Solve the balance equations and choose the least nonnegative solution."""
    n = len(c)
    assert len(target) == len(places)
    out = [[] for _ in c]
    for (i, j, b, a, s, cap), t in zip(places, target):
        require(0 <= t and (cap is None or t <= cap))
        step = Fraction(s - t, b * c[i])
        out[i].append((j, step))
        out[j].append((i, -step))
    queue, shift = [0], {0: Fraction(0)}
    for i in queue:
        for j, step in out[i]:
            if j not in shift:
                shift[j] = shift[i] + step
                queue.append(j)
            require(shift[j] == shift[i] + step)
    assert len(shift) == n
    scale = lcm(*c, *(v.denominator for v in shift.values()))
    h = [int(scale * shift[i]) for i in range(n)]
    x, mod = 0, 1
    for s, k in zip(h, c):
        q = scale // k
        g = gcd(q, mod)
        require((x + s) % g == 0)
        x += mod * ((-(x + s) // g * pow(mod // g, -1, q // g)) % (q // g))
        mod *= q // g
    x -= (x + min(h)) // mod * mod
    return tuple((x + s) * k // scale for s, k in zip(h, c))


def max_prefix(group, edges, z, r, k):
    x = list(z)
    x[r] = k
    for _ in range(len(group) - 1):
        y = x.copy()
        for i, j, b, a, s in edges:
            y[j] = min(y[j], (b * x[i] + s) // a)
        x = y
    require(x[r] == k and all(b * x[i] + s >= a * x[j]
                              for i, j, b, a, s in edges))
    return tuple(x)


class Terms:
    """Acyclic expressions. T=letter, J=join, F=filter, S=tagged strong node."""

    def __init__(self, n):
        self.n = n
        self.zero = (0,) * n
        self.node = [('E',)]
        self.counts = [self.zero]
        self.letters = [self.add(('T', i), tuple(int(j == i) for j in range(n)))
                        for i in range(n)]
        self.memo = {}
        self.bound = {}
        self.visits = {}

    def add(self, node, counts):
        self.node.append(node)
        self.counts.append(counts)
        return len(self.node) - 1

    def join(self, x, y):
        if not x or not y:
            return x or y
        return self.add(('J', x, y),
                        tuple(a + b for a, b in zip(self.counts[x], self.counts[y])))

    def chain(self, items):
        items = [x for x in items if x]
        while len(items) > 1:
            items = [self.join(x, y) for x, y in zip(items[::2], items[1::2])] + (
                items[-1:] if len(items) % 2 else [])
        return items[0] if items else 0

    def repeat(self, x, times):
        assert times >= 0
        result = 0
        while times:
            if times % 2:
                result = self.join(result, x)
            times //= 2
            if times:
                x = self.join(x, x)
        return result

    def project(self, x, lo, hi):
        assert all(0 <= a <= b <= z for a, b, z in zip(lo, hi, self.counts[x]))
        if lo == hi:
            return 0
        return self.add(('F', x, lo), tuple(b - a for a, b in zip(lo, hi)))

    def tag(self, x, size, ancestor_cuts):
        t = self.add(('S', x), self.counts[x])
        self.bound[t] = ((1 + (size + 1) * ancestor_cuts)
                         * size * (ancestor_cuts + 1))
        self.visits[t] = 0
        return t

    def emit(self, x):
        return self._emit(x, self.zero, self.counts[x])

    def _emit(self, x, lo, hi):
        if lo == hi:
            return 0
        # Canonical empty intervals even when a join or filter shifted ranks.
        lo, hi = zip(*((l, h) if l < h else (0, 0) for l, h in zip(lo, hi)))
        key = (x, lo, hi)
        if key in self.memo:
            return self.memo[key]
        kind, *args = self.node[x]
        if kind == 'T':
            y = x
        elif kind == 'J':
            left, right = args
            k = self.counts[left]
            a = self._emit(left, tuple(map(min, lo, k)), tuple(map(min, hi, k)))
            b = self._emit(right,
                           tuple(max(0, l - v) for l, v in zip(lo, k)),
                           tuple(max(0, h - v) for h, v in zip(hi, k)))
            y = self.join(a, b)
        elif kind == 'F':
            child, offset = args
            y = self._emit(child,
                           tuple(v + l for v, l in zip(offset, lo)),
                           tuple(v + h for v, h in zip(offset, hi)))
        else:
            assert kind == 'S'
            self.visits[x] += 1
            assert self.visits[x] <= self.bound[x]  # General.md (6)
            y = self._emit(args[0], lo, hi)
        assert self.counts[y] == tuple(h - l for l, h in zip(lo, hi))
        self.memo[key] = y
        return y

    def used(self, root):
        todo = [root]
        seen = set()
        while todo:
            x = todo.pop()
            if x in seen:
                continue
            seen.add(x)
            kind, *args = self.node[x]
            assert kind in ('E', 'T', 'J')
            if kind == 'J':
                todo.extend(args)
        return sorted(seen)

    def verify(self, root, edges, z):
        assert self.counts[root] == tuple(z)
        used = self.used(root)
        for i, j, b, a, s in edges:
            low = {}
            for x in used:
                kind, *args = self.node[x]
                if kind == 'J':
                    u, v = args
                    change = b * self.counts[u][i] - a * self.counts[u][j]
                    low[x] = min(low[u], change + low[v])
                else:
                    low[x] = -a if kind == 'T' and args[0] == j else 0
            require(s + low[root] >= 0)


class System:
    def __init__(self, n, places):
        self.n = n
        self.group = frozenset(range(n))
        self.places = tuple(places)
        edges = []
        links = [[] for _ in range(n)]
        for i, j, b, a, s, cap in self.places:
            assert 0 <= i < n and 0 <= j < n and i != j
            assert b > 0 and a > 0 and s >= 0 and (cap is None or s <= cap)
            edges.append((i, j, b, a, s))
            if cap is not None:
                edges.append((j, i, a, b, cap - s))
            links[i].append((j, Fraction(b, a)))
            links[j].append((i, Fraction(a, b)))
        self.edges = tuple(edges)
        queue, rel = [0], {0: Fraction(1)}
        for i in queue:
            for j, ratio in links[i]:
                if j not in rel:
                    rel[j] = rel[i] * ratio
                    queue.append(j)
                assert rel[j] == rel[i] * ratio
        assert len(rel) == n
        scale = lcm(*(x.denominator for x in rel.values()))
        self.c = tuple(int(scale * rel[i]) for i in range(n))
        assert gcd(*self.c) == 1

    def group_gcd(self, group):
        return gcd(*(self.c[i] for i in group))

    def least(self, group):
        return min(group, key=lambda i: (self.c[i], i))

    def parameter(self):
        result = 1
        for h in set(self.c):
            high = frozenset(i for i in self.group if self.c[i] >= h)
            for part in components(high, inside(self.edges, high), directed=False):
                result = max(result, self.c[self.least(part)] // self.group_gcd(part))
        return result

    def restriction(self, z, group):
        return tuple(v if i in group else 0 for i, v in enumerate(z))

    def weave(self, group, edges, z, r, child):
        t = self.terms
        assert t.counts[child] == self.restriction(z, group - {r})
        prev = t.zero
        pieces = []
        for k in range(z[r] + 1):
            end = max_prefix(group, edges, z, r, k)
            require(all(a <= b for a, b in zip(prev, end)))
            if k:
                pieces.append(t.letters[r])
            smaller = group - {r}
            pieces.append(t.project(child, self.restriction(prev, smaller),
                                    self.restriction(end, smaller)))
            prev = end
        require(prev == z)
        return t.chain(pieces)

    def primitive(self, group, edges, ancestor_cuts):
        t = self.terms
        if len(group) == 1:
            return t.letters[next(iter(group))]
        g = self.group_gcd(group)
        short = [arc for arc in edges
                 if arc[4] * g < arc[2] * self.c[arc[0]]]
        parts = components(group, short, directed=True)
        if len(parts) > 1:
            items = []
            for part in parts:
                y = self.primitive(part, inside(edges, part), ancestor_cuts)
                items.append(t.repeat(y, self.group_gcd(part) // g))
            return t.chain(items)
        z = tuple(x // g if i in group else 0 for i, x in enumerate(self.c))
        r = self.least(group)
        smaller = group - {r}
        w = self.primitive(smaller, inside(edges, smaller),
                           ancestor_cuts + z[r] + 2)
        child = t.repeat(w, self.group_gcd(smaller) // g)
        word = self.weave(group, edges, z, r, child)
        return t.tag(word, len(group), ancestor_cuts)

    def arbitrary(self, group, edges, z):
        t = self.terms
        if not any(z):
            return 0
        if len(group) == 1:
            r = next(iter(group))
            return t.repeat(t.letters[r], z[r])
        parts = components(group, edges, directed=False)
        if len(parts) > 1:
            return t.chain([self.arbitrary(part, inside(edges, part),
                                           self.restriction(z, part))
                            for part in parts])

        g = self.group_gcd(group)
        pieces = []
        while True:
            levels = {i: z[i] // (self.c[i] // g) for i in group}
            values = sorted({0, *levels.values()})
            gap = next(((a, b) for a, b in zip(values, values[1:]) if b - a >= 2),
                       None)
            if gap is None:
                break
            low, high = gap
            times = high - low - 1
            part = frozenset(i for i in group if levels[i] >= high)
            word = self.primitive(part, inside(edges, part), 0)
            # Compile first. No filters in this balanced block are inherited later.
            times *= self.group_gcd(part) // g
            piece = t.repeat(t.emit(word), times)
            pieces.append(piece)
            used = t.counts[piece]
            z = tuple(a - b for a, b in zip(z, used))
            assert min(z) >= 0
            edges = tuple((i, j, b, a, s + b * used[i] - a * used[j])
                          for i, j, b, a, s in edges)
            require(all(e[4] >= 0 for e in edges))

        r = self.least(group)
        assert z[r] < (len(group) + 1) * (self.c[r] // g)
        smaller = group - {r}
        child = self.arbitrary(smaller, inside(edges, smaller),
                               self.restriction(z, smaller))
        pieces.append(self.weave(group, edges, z, r, child))
        return t.chain(pieces)

    def solve(self, *, z=None, target=None):
        assert (z is None) != (target is None)
        self.terms = Terms(self.n)
        try:
            if z is None:
                z = min_counts(self.c, self.places, target)
            assert len(z) == self.n and min(z) >= 0
            z = tuple(z)
            require(all(s + b * z[i] >= a * z[j] for i, j, b, a, s in self.edges))
            word = self.arbitrary(self.group, self.edges, z)
            out = self.terms.emit(word)
            self.terms.verify(out, self.edges, z)
            if target is not None:
                assert all(s + b * z[i] - a * z[j] == goal
                           for (i, j, b, a, s, _), goal in zip(self.places, target))
            return self.terms, out
        except Impossible:
            return None
