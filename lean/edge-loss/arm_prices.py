"""Two prices for a fixed arm, exact arithmetic and witnesses (Python 3.12)."""
from collections import defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations


def bits(s):
    while s:
        yield s & -s
        s &= s-1


class Arm:
    """Vertices are numbered from 0; store a vertex as one bit."""
    def __init__(self, n, edges, ports=(0,)):
        self.n = n
        self.full = (1 << n)-1
        self.ports = sum(1 << i for i in set(ports))
        assert 0 < self.ports <= self.full
        self.adj = {i: 0 for i in bits(self.full)}
        for x, y in edges:
            u, v = 1 << x, 1 << y
            assert u != v
            self.adj[u] |= v
            self.adj[v] |= u

    def stable(self, s):
        return all(not self.adj[i] & s for i in bits(s))

    def moves(self, s):
        for a in bits(self.ports):
            if s & a:
                yield s-a, 0, 2, ('D', a)
                for b in bits(self.adj[a]):
                    if b & s:
                        yield s-a-b, 2, 0, ('U', a, b)
                    else:
                        yield s-a+b, 0, 2, ('L', a, b)
            else:
                yield s+a, 0, 0, ('C', a)
        for a in bits(s):
            for b in bits(s & self.adj[a]):
                for c in bits(self.adj[b] & ~s):
                    yield s-a-b+c, 1, 1, ('O', a, b, c)

    def frontier(self):
        # Keep the Pareto pairs (number of jumps + 2U, jumps + 2(D+L)).
        # At a fixed configuration the third statistic is already fixed.
        start = (self.full, 0, 0)
        todo = deque([start])
        live = defaultdict(set)
        live[self.full].add((0, 0))
        back = {start: None}
        while todo:
            prev = todo.popleft()
            s, a, b = prev
            if (a, b) not in live[s]:
                continue
            for t, da, db, move in self.moves(s):
                x, y = a+da, b+db
                if any(r <= x and z <= y for r, z in live[t]):
                    continue
                live[t] = {(r, z) for r, z in live[t] if r < x or z < y}
                live[t].add((x, y))
                nxt = t, x, y
                back[nxt] = prev, move
                todo.append(nxt)
        result = {}
        for s, pairs in sorted(live.items()):
            if not self.stable(s):
                continue
            for a, b in sorted(pairs):
                steps = []
                v = s, a, b
                while back[v]:
                    v, move = back[v]
                    steps.append(move)
                result.setdefault((self.n-s.bit_count(), a, b), tuple(reversed(steps)))
        return result


def cross(x, y, z):
    return (y[0]-x[0])*(z[1]-x[1])-(y[1]-x[1])*(z[0]-x[0])


def primal(rows):
    """Enumerate the supports of the vertices of the mixing polytope."""
    candidates = []
    rows = sorted(rows)
    delta = {r: (r[1]-r[0], r[2]-r[0]) for r in rows}
    def try_mix(weights):
        if not min(weights.values()) > 0:
            return
        if any(sum(w*delta[r][i] for r, w in weights.items()) > 0 for i in (0, 1)):
            return
        z = sum(weights.values())
        candidates.append((Q(sum(w*r[0] for r, w in weights.items()), z),
                           {r: Q(w, z) for r, w in weights.items()}))
    for x in rows:
        try_mix({x: 1})
    for x, y in combinations(rows, 2):
        for i in (0, 1):
            a, b = delta[x][i], delta[y][i]
            if a*b < 0:
                try_mix({x: abs(b), y: abs(a)})
    for x, y, z in combinations(rows, 3):
        a, b, c = delta[x], delta[y], delta[z]
        zero = (0, 0)
        u, v, w = cross(zero, b, c), cross(zero, c, a), cross(zero, a, b)
        if u*v > 0 and u*w > 0:
            try_mix({x: abs(u), y: abs(v), z: abs(w)})
    return min(candidates, key=lambda t: (t[0], len(t[1])))


def dual(rows):
    # Cut off a vertex of the upper approximation with one violated row.
    limit = 2*max(r[0] for r in rows)+2
    base = {(1, 0, 0), (0, 1, 0), (1, 0, limit), (0, 1, limit)}
    active = set()
    def vertices():
        for c, a, b in sorted(active):
            lines = base | {(a-c-x+d, b-c-y+d, d-c) for d, x, y in active}
            for (l, m, z), (u, v, w) in combinations(sorted(lines), 2):
                det = l*v-m*u
                if not det:
                    continue
                p, q = Q(z*v-m*w, det), Q(l*w-z*u, det)
                if min(p, q) < 0 or max(p, q) > limit:
                    continue
                yield min(h+p*(r-h)+q*(s-h) for h, r, s in active), p, q
    p = q = Q(1, 2)
    best = None
    while True:
        cost, row = min((h+p*(r-h)+q*(s-h), (h, r, s)) for h, r, s in rows)
        if cost == best:
            return cost, p, q
        assert row not in active
        active.add(row)
        best, p, q = max(vertices(), key=lambda t: (t[0], -max(t[1:]), -sum(t[1:])))


def named(spec, ports='a'):
    edges = [tuple(ord(x)-97 for x in e) for e in spec.split()]
    n = max([0]+[i for e in edges for i in e])+1
    return Arm(n, edges, (ord(i)-97 for i in ports))


def report(spec, ports='a'):
    a = named(spec, ports)
    rows = a.frontier()
    loss, w = primal(rows)
    cost, p, q = dual(rows)
    assert loss == cost
    alpha = a.n-min(r[0] for r in rows)
    excess = cost+alpha-a.n
    def word(r):
        return ''.join(t[0] for t in rows[r]) or '-'
    print(a.n, alpha, 'loss', cost, 'excess', excess, 'prices', p, q)
    print(' '.join(f'{t}*{word(r)}{r}' for r, t in w.items()))
    return a, rows, w
