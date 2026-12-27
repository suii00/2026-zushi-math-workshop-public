"""Prices for any fixed exterior in ExteriorPrice.md."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations

from arm_prices import Arm, dual
from check_price_transfer import exact
from check_rank_three_small import graphs


def fib(t):
    a, b = 0, 1
    for _ in range(t):
        a, b = b, a+b
    return a


def polygon(t, flag=False):
    """Return the inequalities A*a+B*w<=C on (a,w)."""
    f, g = fib(t), fib(t+1)
    assert t >= 0 and not (t == 0 and flag)
    out = [(-1, 0, 0), (1, 0, f+g), (1, -2, 0),
           (-1, 1, g), (1, -1, f), (-f, -g, -1)]
    if flag:
        out.append((0, -(f+g), -1))
    return out


def crossings(planes):
    for (u, v, k), (p, q, d) in combinations(sorted(planes), 2):
        det = u*q-p*v
        if det:
            yield Q(k*q-d*v, det), Q(d*u-k*p, det)


def inside(z, poly):
    return all(u*z[0]+v*z[1] <= k for u, v, k in poly)


def price(row, a, w):
    c, A, B = row
    return c+(A-c)*w+Q(B-A, 2)*a


@cache
def solve(rows, t, flag=False):
    poly = polygon(t, flag)
    lines = set(poly)
    choices = set()
    while True:
        best, a, w = max((min((price(r, x, y) for r in choices),
                              default=0), x, y)
                         for x, y in crossings(lines) if inside((x, y), poly))
        value, r = min((price(r, a, w), r) for r in rows)
        if r in choices:
            assert best == value
            return value, a, w
        c, A, B = r
        for d, E, F in choices:
            lines.add((B-A-F+E, 2*(A-c-E+d), 2*(d-c)))
        choices.add(r)


@cache
def vertices(t, flag):
    p = polygon(t, flag)
    return set(z for z in crossings(p) if inside(z, p))


def distances(adj, x):
    queue = [x]
    d = {x: 0}
    for i in queue:
        for j in adj[i]:
            if j not in d:
                d[j] = d[i]+1
                queue.append(j)
    return d


def mark(adj, d):
    red = set()
    for i in sorted(d, key=d.__getitem__):
        if d[i] == 1 and any(d[j] == 1 for j in adj[i]):
            red.add(i)
        if any(j in red and d[j] == d[i]-1 for j in adj[i]):
            red.add(i)
    return red


def weights(d, red, t, a, w):
    f, g = fib(t), fib(t+1)
    u = {}
    for y, i in d.items():
        if not i:
            u[y] = a
        elif t == 0:
            u[y] = 1
        elif a == f+g or (a == 0 and w == g):
            u[y] = fib(max(t+2-i, 2))
        elif a == 2*f and w == f:
            u[y] = f if i == 1 else fib(max(t+2-i, 2))
        else:
            z = min(w, a) if y in red else a
            u[y] = min(1, fib(i-1)*z+fib(i)*w)
    return u


def audit(adj, x, r):
    d = distances(adj, x)
    t, red = d[r], mark(adj, d)
    flag = r in red
    shortcut = any(adj[x] & adj[y] and distances(adj, y)[r] == t-1 for y in adj[x])
    assert flag == shortcut
    cases = 0
    for a, w in vertices(t, flag):
        u = weights(d, red, t, a, w)
        assert u[x] == a and all(w-a <= u[y] <= w for y in adj[x])
        assert all(u[i]+u[j] >= u[k] for j in adj for i in adj[j] for k in adj[j] if i != k)
        assert 0 <= u[r] <= 1
        assert all(1-u[r] <= u[i] <= 1+u[r] for i in adj[r])
        cases += 1
    return cases


def exterior():
    graphs_seen = roots = vertices_seen = 0
    for n, edges in graphs(6):
        adj = {i: set() for i in range(n)}
        for i, j in edges:
            adj[i].add(j)
            adj[j].add(i)
        graphs_seen += 1
        for x in adj:
            for r in adj:
                vertices_seen += audit(adj, x, r)
                roots += 1
    print("exteriors", graphs_seen, "pairs", roots, "weights", vertices_seen)


def packets(t, flag, m, e):
    # m = D-C. Start with all cheap pairings. Buy or dispose of the rest.
    f, g = fib(t), fib(t+1)
    if m <= 0:
        return -m*g+max(0, e-m)*(f+g)
    if e >= m:
        return m*f+(e-m)*(f+g)
    if t == 0:
        return max(e-m, -m)
    if 2*e >= m:
        return (2*e-m)*f
    if flag:
        if e >= 0:
            return Q(2*e-m, f+g)
        if e*g >= -m*f:
            return Q(e-m, f+g)
        return Q(-m, g)
    if e*g >= -m*f:
        return Q(2*e-m, 2*f+g)
    return Q(-m, g)


def cones():
    count = 0
    for t in range(19):
        for flag in range(int(t > 0)+1):
            hull = vertices(t, flag)
            for m in range(-15, 16):
                for e in range(-15, 16):
                    exact = max(e*a-m*w for a, w in hull)
                    assert exact == packets(t, flag, m, e), (t, flag, m, e)
                    count += 1
    print("support checks", count)


class External:
    """Each call involving an arm uses a fresh adjacent pair of sites."""
    def __init__(self, t, triangle=False):
        self.t = t
        self.red = triangle
        self.p = set()
        self.moves = 0
        self.letters = Counter()
        self.edges = {frozenset((i, i+1)) for i in range(t)}
        if triangle:
            self.edges.update((frozenset((0, -1)), frozenset((-1, 1))))

    def play(self, *path):
        r = self.t
        for v, w in zip(path, path[1:]):
            assert frozenset((v, w)) in self.edges
        assert len(path) == len(set(path))
        if len(path) == 3:
            a, b, c = path
            assert a in self.p and b in self.p and c not in self.p
        else:
            assert path[0] == r
            if len(path) == 1 and r not in self.p:
                self.moves -= 1
            elif len(path) == 2:
                # Root U or L.
                assert r in self.p
        self.moves += 1
        self.p.symmetric_difference_update(path)

    def arm(self, letter, v=1):
        self.letters[letter] += 1
        a, b = "port", "tip"
        self.edges.update((frozenset((0, a)), frozenset((a, b))))
        if letter == "U":
            self.p.update((a, b))
            self.play(b, a, 0)
        elif letter == "C":
            if self.t:
                self.play(v, 0, a)
            else:
                self.play(0, a)
            assert a in self.p
            self.p.remove(a)
        elif letter == "L":
            self.p.add(a)
            self.play(0, a, b)
            assert b in self.p
            self.p.remove(b)
        else:
            assert letter == "D"
            self.p.add(a)
            if self.t:
                self.play(a, 0, v)
            else:
                self.play(0, a)
            assert a not in self.p

    def supply(self, i):
        assert 0 <= i <= self.t
        if i == self.t:
            self.play(i)
        elif i == self.t-1:
            self.supply(i+1)
            self.play(i+1, i)
        else:
            self.supply(i+1)
            self.supply(i+2)
            self.play(i+2, i+1, i)

    def deposit(self, i):
        if i == 0 and not self.red:
            self.arm("U")
        elif i == 1 or i == -1:
            self.arm("U")
            self.arm("D", i)
        else:
            j = -1 if self.red and i == 2 else i-2
            self.deposit(i-1)
            self.deposit(j)
            self.play(j, i-1, i)

    def check(self, m, e):
        assert self.p == set()
        d, u, c, l = (self.letters[j] for j in "DUCL")
        assert (d-c, d+l-u) == (m, e)
        assert self.moves-d-2*u+c == packets(self.t, self.red, m, e)
        return self.moves


def balances():
    count = jumps = 0
    for t in range(19):
        f, g = fib(t), fib(t+1)
        # Inject an extra peg into the hub and serve an L.
        b = External(t)
        b.supply(0)
        b.arm("L")
        jumps += b.check(0, 1)
        # One C with the hub filled by a U.
        b = External(t)
        b.arm("U")
        if t:
            b.supply(1)
        b.arm("C")
        jumps += b.check(-1, -1)
        # Consume a D and return to a filled hub.
        b = External(t)
        b.p.add(0)
        b.arm("D")
        if t >= 2:
            b.supply(2)
            b.play(2, 1, 0)
        elif t == 1:
            b.play(1, 0)
        else:
            b.play(0)
        assert b.p == {0}
        b.p.clear()
        jumps += b.check(1, 1)
        # Carry the inputs to the root and consume the last pair.
        for red in range(int(t > 0)+1):
            b = External(t, red)
            if t == 0:
                b.arm("U")
                b.arm("D")
            else:
                b.deposit(t)
                j = -1 if red and t == 1 else t-1
                b.deposit(j)
                b.play(t, j)
            jumps += b.check(f+g if red else g, 0 if red else -f)
            count += 1
        count += 3
    print("cycles", count, "paid moves", jumps)


def mixture():
    a = tuple(Arm(3, [(0, 1), (1, 2)], (1,)).frontier())
    b = tuple(Arm(5, [(i, i+1) for i in range(4)]).frontier())
    rows = tuple(sorted({tuple(p+q for p, q in zip(x, y)) for x in a for y in b}))
    for t, expected in ((0, (1, Q(5, 2), 3)), (1, (Q(4, 3), Q(8, 3), Q(7, 2)))):
        result = tuple(solve(r, t)[0] for r in (a, b, rows))
        assert result == expected
        print("mixed", t, *(str(x) for x in result))


def paths():
    tests = 0
    for n in range(2, 13):
        edges = [(i, i+1) for i in range(n-1)]
        for p in {0, 1, n//2}:
            rows = tuple(sorted(Arm(n, edges, (p,)).frontier()))
            full = dual(rows)[0]
            last = 0
            for t in range(2*n+9):
                low = solve(rows, t, t != 0)
                high = solve(rows, t)
                assert last <= low[0] <= high[0] <= full
                for value, a, w in (low, high):
                    assert exact(n, edges, (p,), w-a/2, a/2) == value
                tests += 2
                if low[0] == full:
                    break
                last = high[0]
            if full == n//2:
                continue
            assert low[0] == full
            if (n, p) in ((3, 1), (5, 1), (11, 0)):
                print(n, p, "limit", full, "first both", t)
                for i in range(t+1):
                    print(i, solve(rows, i)[0], solve(rows, i, i > 0)[0])
    print("path checks", tests)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    cones()
    exterior()
    balances()
    mixture()
    paths()
