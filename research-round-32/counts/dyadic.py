"""Dyadic.md 第4〜7節。量化式を二の冪の移動に直し、真の式の列を作る。"""

from collections import Counter
from itertools import product


def bits(x):
    while x:
        bit = x & -x
        yield bit
        x -= bit


def literal(alpha, j):
    return alpha[abs(j) - 1] == (j > 0)


def truth(quantifiers, clauses, alpha=()):
    if len(alpha) == len(quantifiers):
        return all(any(literal(alpha, j) for j in row) for row in clauses)
    combine = all if quantifiers[len(alpha)] == "A" else any
    return combine(truth(quantifiers, clauses, alpha + (b,)) for b in (0, 1))


class Layer:
    """s=0 は +、s=1 は -。点の所属は共通部分 None、各組 (l,b)、連絡点 J。"""

    def __init__(self, quantifiers, clauses, i=1):
        self.quantifiers, self.clauses = quantifiers, clauses
        n, m = len(quantifiers), len(clauses)
        assert n and m and set(quantifiers) <= {"E", "A"}
        assert all(1 <= abs(x) <= n for row in clauses for x in row)
        self.n, self.i = n, i
        self.u, self.eta = 1 << i, 1 << (n + 1)
        self.R = 1 << (16 * (n+m+1) * self.eta - 1).bit_length()
        self.Q = self.R**i
        self.A = sum(self.R**j for j in range(i, n+2))
        self.E = self.eta + sum(self.R**j for j in range(1, i))
        self.groups = list(product(range(1, i), (0, 1)))
        self.child = None
        if i > n:
            self.owner, self.edges, self.X = [], [], {}
            self.p = [Counter(), Counter()]
        else:
            t = self.child = Layer(quantifiers, clauses, i+1)
            self.owner = [c if c in self.groups else None for c in t.owner]
            self.edges, self.X = t.edges.copy(), t.X
            self.p = [p.copy() for p in t.p]
        self.C = [self.point(), self.point()]
        if self.child is None:
            self.leaf()
        else:
            self.wrap()
        self.M = 1 << (2 * self.F).bit_length()
        for s in (0, 1):
            self.p[s][self.C[s]] = self.M - self.F
        self.extra_edges()

    def point(self, c=None):
        v = len(self.owner)
        self.owner.append(c)
        return v

    def arc(self, s, u, v, d):
        self.edges.append((v, u, d) if s else (u, v, d))

    def extra_edges(self):
        # §4.3 逆向きの起動中にも C^- を動かさない。
        self.hub = self.point()
        self.Y = self.point()
        self.arc(0, self.C[1], self.Y, 1)
        self.D = {c: self.point(c) for c in [None, *self.groups]}
        for v, c in enumerate(self.owner):
            if v not in (self.D[c], self.C[1]):
                self.arc(0, self.D[c], v, 1)
        self.J = None
        if self.i > 1 and self.quantifiers[self.i-2] == "A":
            self.J = self.point("J")
            for b in (0, 1):
                self.arc(0, self.J, self.D[self.i-1, b], 1)
        for v in range(len(self.owner)):
            if v != self.hub:
                for s in (0, 1):
                    self.arc(s, self.hub, v, self.M)

    def leaf(self):
        self.V, self.W, self.S, self.B = {}, {}, {}, {}
        q, e = self.Q, self.eta
        self.F = 2 * self.n * q + len(self.clauses) * (q - e)
        for s in (0, 1):
            for j in range(len(self.clauses)):
                v = self.B[s, j] = self.point()
                self.p[s][v] = q - e
                self.arc(s, v, self.C[s], q)
            for c in self.groups:
                x = self.X[s, c] = self.point(c)
                v = self.V[s, c] = self.point(c)
                w = self.W[s, c] = self.point(c)
                a = self.S[s, c] = self.point()
                self.p[s][x], self.p[s][v] = q - e, e
                self.arc(s, x, w, e)
                self.arc(s, v, w, e)
                self.arc(s, w, self.C[s], q)
                self.arc(s, x, a, q)
                self.arc(s, a, self.C[s], e)
                ell, b = c
                for j, row in enumerate(self.clauses):
                    if (ell if b else -ell) in row:
                        self.arc(s, a, self.B[s, j], e)

    def wrap(self):
        i, t = self.i, self.child
        self.H = 4 * t.M
        k = len(self.groups)
        self.T = t.M - k * t.A
        self.F = self.T + self.eta + 2*self.u + k*(self.n+2-i)*self.H
        self.chains, self.select, self.pay = {}, {}, {}
        for s in (0, 1):
            demands = {c: [] for c in [None, *self.groups]}
            for v, x in t.p[1-s].items():
                demands[self.owner[v]].extend(((v,), d) for d in bits(x))
            choices = (0, 1) if self.quantifiers[i-1] == "E" else (1-s,)
            demands[None].append((tuple(self.X[1-s, (i, b)] for b in choices),
                                  self.eta))
            for c, items in demands.items():
                out = self.C[s] if c is None else self.point(c)
                h = [self.point(c) for _ in items]
                g = [self.point(c) for _ in range(len(items)+1)]
                for j, (vs, d) in enumerate(items):
                    for v in vs:
                        self.arc(s, v, h[j], d)
                    self.arc(s, h[j], g[j], self.u)
                    self.arc(s, h[j], g[j+1], self.u)
                for v in g:
                    self.arc(s, v, out, 2*self.u)
                self.p[s][g[0]] = self.p[s][g[-1]] = self.u
                self.chains[s, c] = (items, h, g, out)
                if c is None:
                    self.select[1-s] = h[-1]
                    self.p[1-s][h[-1]] = self.eta
                else:
                    self.p[s][out] = self.Q - 2*self.u
                    for q in bits(self.A):
                        a = self.pay[s, c, q] = self.point()
                        self.p[s][a] = self.H - q
                        self.arc(s, out, a, q)
                        self.arc(s, a, self.C[s], self.H)

    def canonical(self, s, alpha):
        assert len(alpha) == self.i-1
        p = self.p[s].copy()
        for ell, b in enumerate(alpha, 1):
            p[self.X[s, (ell, b)]] += self.eta
        return p

# 以下、一つの連続実行を (始点, 終点, 量, 合計) と書く。


def transfer_between_activations(t, s, left, right):
    """§2 の逆行を、起動後に残る eta 個ずつの移動に用いる。"""
    reserve = t.C[s]
    runs = []

    def move_reserve(v):
        nonlocal reserve
        if v != reserve:
            if reserve != t.hub:
                runs.append((reserve, t.hub, t.M, t.M))
            if v != t.hub:
                runs.append((t.hub, v, t.M, t.M))
            reserve = v

    unit = {(u, v) if not s else (v, u) for u, v, d in t.edges if d == 1}
    for v, w in zip(left, right, strict=True):
        c, e = t.owner[v], t.owner[w]
        path = [v, t.D[c]]
        if c != e:
            assert t.J is not None and c[0] == e[0] == t.i-1
            path.extend((t.J, t.D[e]))
        path.append(w)
        for a, b in zip(path, path[1:]):
            if (a, b) in unit:
                runs.append((a, b, 1, t.eta))
            else:
                assert (b, a) in unit
                move_reserve(b)
                runs.append((b, a, 1, t.M - t.eta))
                reserve = a
    move_reserve(t.C[1-s])
    return runs


def leaf_launch(t, s, alpha):
    q, e = t.Q, t.eta
    runs, rest = [], []
    clauses = {}
    for j, row in enumerate(t.clauses):
        x = next(x for x in row if literal(alpha, x))
        clauses.setdefault((abs(x), int(x > 0)), []).append(j)
    for c in t.groups:
        ell, b = c
        x, v, w, a = t.X[s, c], t.V[s, c], t.W[s, c], t.S[s, c]
        if alpha[ell-1] == b:
            rest.append(v)
            runs.append((x, a, q, q))
            left = q
            for j in clauses.get(c, []):
                runs.append((a, t.B[s, j], e, e))
                runs.append((t.B[s, j], t.C[s], q, q))
                left -= e
            runs.append((a, t.C[s], e, left))
        else:
            runs.extend(((x, w, e, q-e), (v, w, e, e), (w, t.C[s], q, q)))
    return runs, rest


def launch(t, s, alpha=()):
    """式が真のときの起動の列と、最後に eta 個ずつ残る点を返す。"""
    if t.child is None:
        return leaf_launch(t, s, alpha)
    if t.quantifiers[t.i-1] == "A":
        pair = (0, 1)
    else:
        b = next(b for b in (0, 1)
                 if truth(t.quantifiers, t.clauses, alpha + (b,)))
        pair = (b, b)
    runs = [(t.select[s], t.X[s, (t.i, pair[s])], t.eta, t.eta)]
    a, left = launch(t.child, s, alpha + (pair[s],))
    b, right = launch(t.child, 1-s, alpha + (pair[1-s],))
    runs.extend(a)
    runs.extend(transfer_between_activations(t.child, s, left, right))
    runs.extend((v, u, d, total) for u, v, d, total in reversed(b))
    for c in [None, *t.groups]:
        items, h, g, out = t.chains[s, c]
        amounts = Counter({g[0]: t.u, g[-1]: t.u})
        for j, (vs, d) in enumerate(items):
            source = vs[0] if len(vs) == 1 else vs[pair[1-s]]
            runs.append((source, h[j], d, d))
            runs.append((h[j], g[j], t.u, t.u))
            runs.append((h[j], g[j+1], t.u, d-t.u))
            amounts[g[j]] += t.u
            amounts[g[j+1]] += d-t.u
        for v in g:
            runs.append((v, out, 2*t.u, amounts[v]))
        if c is not None:
            for q in bits(t.A):
                v = t.pay[s, c, q]
                runs.append((out, v, q, q))
                runs.append((v, t.C[s], t.H, t.H))
    rest = [t.X[1-s, (ell, b)] for ell, b in enumerate(alpha, 1)]
    return runs, rest


class Doubles:
    """§8 の変換。整数の重みになるよう全てを二倍する。"""

    def __init__(self, t):
        assert t.i == 1
        self.weights = [2] * len(t.owner)
        self.paths = {}
        self.inputs = []
        self.back = []
        for u, v, q in t.edges:
            path = [u]
            if q == 1:
                path.append(self.point(1))
            else:
                for j in range(1, q.bit_length()):
                    path.append(self.point(2 << j))
                for j in range(q.bit_length()-2, 0, -1):
                    path.append(self.point(2 << j))
            path.append(v)
            self.paths[u, v, q] = path
        self.goal = self.point(2*t.M)
        self.start = set()
        for v, count in t.p[0].items():
            for q in bits(count):
                if q == 1:
                    self.start.add(v)
                else:
                    a = self.point(2*q)
                    self.start.add(a)
                    self.inputs.append(self.down(a, v))
                    self.back.append(self.down(self.goal, a))
        self.output = list(reversed(self.down(self.goal, t.C[0])))
        self.back.append(self.down(self.goal, t.C[0]))

    def point(self, weight):
        index = len(self.weights)
        self.weights.append(weight)
        return index

    def down(self, source, sink):
        path = [source]
        w = self.weights[source]
        assert w > self.weights[sink]
        while w > 2*self.weights[sink]:
            w //= 2
            path.append(self.point(w))
        path.append(sink)
        return path

    def links(self):
        for group in (self.paths.values(), self.inputs, self.back, [self.output]):
            for path in group:
                yield from zip(path, path[1:])

    def execute(self, runs):
        state = Counter(self.start)
        count = 0

        def send(path, amount):
            nonlocal count
            for u, v in zip(path, path[1:]):
                step = max(self.weights[u], self.weights[v])
                assert amount > 0 and amount % step == 0
                assert state[u] * self.weights[u] >= amount
                state[u] -= amount // self.weights[u]
                state[v] += amount // self.weights[v]
                count += amount // step

        for path in self.inputs:
            send(path, self.weights[path[0]])
        for u, v, d, total in runs:
            send(self.paths[u, v, d], 2*total)
        send(self.output, self.weights[self.goal])
        assert state == Counter({self.goal: 1})
        return count
