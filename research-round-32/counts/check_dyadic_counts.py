"""DyadicCounts.md の合計、回数と二分木への変換。Python 3.12。"""

from collections import Counter, deque
from heapq import heapify, heappop, heappush
from itertools import product

from dyadic import bits


def shortest(s, edges, target):
    queue, seen = deque([(s, [])]), {s}
    while queue:
        x, path = queue.popleft()
        if x[target] == sum(s):
            return path
        for i, (u, v, q) in enumerate(edges):
            if x[u] < q:
                continue
            y = list(x)
            y[u] -= q
            y[v] += q
            y = tuple(y)
            if y not in seen:
                queue.append((y, path + [i]))
                seen.add(y)
    return None


class Net:
    """手の消費と出力は両端の重みだけから決まる。"""

    def __init__(self):
        self.w, self.edges = [], []
        self.s, self.t = set(), set()

    def point(self, weight):
        assert weight > 0 and weight & (weight-1) == 0
        v = len(self.w)
        self.w.append(weight)
        return v

    def move(self, u, v, f):
        a = len(self.edges)
        i, j = self.w[u], self.w[v]
        assert f > 0 and (2*i == j or 2*j == i)
        self.edges.append((u, v, 1 if i > j else 2, 2 if i > j else 1, f))
        return a

    def check(self, binary=False):
        n = len(self.w)
        inc, out = [[] for _ in range(n)], [[] for _ in range(n)]
        assert self.s.isdisjoint(self.t) and len(self.t) == 1
        assert sum(self.w[v] for v in self.s) == sum(self.w[v] for v in self.t)
        assert len({(u, v) for u, v, *_ in self.edges}) == len(self.edges)
        balance = Counter(self.s)
        for u, v, a, b, f in self.edges:
            inc[v].append((u, b, f))
            out[u].append((v, a, f))
            assert self.w[u] * a == self.w[v] * b
            balance[u] -= a*f
            balance[v] += b*f
            if binary:
                assert f & (f-1) == 0
        assert balance == Counter(self.t)
        for rows in (inc, out):
            seen, stack = {0}, [0]
            while stack:
                u = stack.pop()
                for v, _, _ in rows[u]:
                    if v not in seen:
                        seen.add(v)
                        stack.append(v)
            assert len(seen) == n
        if binary:
            for left, right in zip(inc, out):
                assert len(left) + len(right) <= 3
                for side in (left, right):
                    assert 1 <= len(side) <= 2 and len({(b, f) for _, b, f in side}) == 1

    def replay(self, events):
        x = Counter(self.s)
        rest = [z for *_, z in self.edges]
        count = 0
        for j in events:
            u, v, a, b, _ = self.edges[j]
            assert x[u] >= a and rest[j] > 0
            x[u] -= a
            x[v] += b
            rest[j] -= 1
            count += 1
        assert not any(rest) and x == Counter(self.t)
        return count


class Completion(Net):
    """§2、3を構成する。全ての点の重みを四倍しておく。"""

    def __init__(self, s, edges, target, f):
        super().__init__()
        self.old, self.target, self.f = edges, target, f
        m = self.m = sum(s)
        assert m & (m-1) == 0 and f > m
        for x in s:
            assert x % 2 == 0 and x < m
            self.point(4)
        h = self.point(4)
        w = self.point(4*m)
        self.t.add(w)
        self.sources = []
        copies = Counter()
        for v, x in enumerate(s):
            for q in bits(x):
                z = self.point(4*q)
                self.s.add(z)
                self.sources.append((v, q, self.path(z, v, 4*q, q+m),
                                     self.path(w, z, 4*m, m)))
                copies[v] += 1
        self.last = self.path(h, w, 4*m, (len(self.s)+1)*m)
        self.original = []
        div, periods = Counter(), Counter()
        for u, v, q in edges:
            div[u] += f*q
            div[v] -= f*q
            periods[v] += f
            self.original.append(self.path(u, v, 4*q if q > 1 else 2, f*q))
        self.supply, self.back = [], []
        for v, x in enumerate(s):
            b = periods[v]*m + div[v] - x + (m if v == target else 0)
            self.supply.append(self.path(h, v, 2, b))
            r = periods[v] + (v == target) + copies[v]
            self.back.append(self.path(v, h, 4*m, r*m))

    def path(self, u, v, fold, total):
        row = [u]
        if fold == 2:
            row.append(self.point(2))
        else:
            while self.w[row[-1]] < fold:
                step = 2*self.w[row[-1]]
                if step == fold == self.w[v]:
                    break
                row.append(self.point(step))
            while self.w[row[-1]] > 2*self.w[v]:
                row.append(self.point(self.w[row[-1]]//2))
        row.append(v)
        result = []
        for a, b in zip(row, row[1:]):
            d = max(self.w[a], self.w[b])//4
            assert total % d == 0
            result.append((self.move(a, b, total//d), d))
        return result

    def complete(self, prefix):
        def send(route, amount):
            for j, d in route:
                assert amount % d == 0
                for _ in range(amount//d):
                    yield j

        for _, q, road, _ in self.sources:
            yield from send(road, q)
        for i in prefix:
            yield from send(self.original[i], self.old[i][2])
        yield from send(self.back[self.target], self.m)
        used = Counter(prefix)
        for i, (u, v, q) in enumerate(self.old):
            assert used[i] <= self.f
            for r in range(self.f):
                a = q if r >= used[i] else 0
                yield from send(self.supply[u], a)
                yield from send(self.supply[v], self.m-a)
                if a:
                    yield from send(self.original[i], q)
                yield from send(self.back[v], self.m)
        for v, _, road, link in self.sources:
            yield from send(self.last, self.m)
            yield from send(link, self.m)
            yield from send(road, self.m)
            yield from send(self.back[v], self.m)
        yield from send(self.last, self.m)


class Split(Net):
    """§4。各点の入る木と出る木、元の手の写し、受け直しを作る。"""

    def __init__(self, old):
        super().__init__()
        self.old = old
        self.up, self.down, self.bridge = {}, {}, {}
        self.copies, self.extra = [], {}
        self.initial, self.target = {}, {}
        incoming, outgoing = [[] for _ in old.w], [[] for _ in old.w]
        for u, v, a, b, f in old.edges:
            row = []
            for q in bits(f):
                x, y = self.point(old.w[u]), self.point(old.w[v])
                outgoing[u].append((q*a, x))
                incoming[v].append((q*b, y))
                row.append((q, self.move(x, y, q)))
            self.copies.append(row)
        for v, weight in enumerate(old.w):
            if v in old.s:
                incoming[v].append((1, -1))
            if v in old.t:
                outgoing[v].append((1, -1))
            p = sum(x for x, _ in incoming[v])
            assert p == sum(x for x, _ in outgoing[v])
            full = 1 << (p-1).bit_length()
            self.extra[v] = []
            for q in bits(full-p):
                x, y = self.point(weight), self.point(weight)
                self.extra[v].append((q, x, self.unit(x, y, q), y))
                outgoing[v].append((q, x))
                incoming[v].append((q, y))
            left = self.tree(v, incoming[v], True)
            right = self.tree(v, outgoing[v], False)
            self.bridge[v] = self.unit(left, right, full)

    def unit(self, x, y, amount):
        assert self.w[x] == self.w[y] and self.w[x] > 1
        z = self.point(self.w[x]//2)
        return (self.move(x, z, amount), self.move(z, y, amount))

    def tree(self, v, row, forward):
        heapify(row)
        while len(row) > 1:
            a, x = heappop(row)
            b, y = heappop(row)
            assert a == b
            parent = self.point(self.old.w[v])
            for leaf in (x, y):
                if leaf == -1:
                    if forward:
                        self.initial[v] = parent
                        self.s.add(parent)
                    else:
                        self.target[v] = parent
                        self.t.add(parent)
                elif forward:
                    self.up[leaf] = (parent, self.unit(leaf, parent, a))
                else:
                    self.down[leaf] = (parent, self.unit(parent, leaf, a))
            heappush(row, (a+b, parent))
        return row[0][1]

    def lift(self, trace):
        # 葉から根、根から葉への経路ごとに手の番号を先に並べる。
        def gather(v):
            while v in self.up:
                v, path = self.up[v]
                yield from path

        def distribute(root, leaf):
            yield from self.bridge[root]
            buffer = []
            while leaf in self.down:
                leaf, path = self.down[leaf]
                buffer.append(path)
            for path in reversed(buffer):
                yield from path

        seen = set()

        def idle(v):
            if v not in seen:
                seen.add(v)
                for q, x, route, y in self.extra[v]:
                    for _ in range(q):
                        yield from distribute(v, x)
                        yield from route
                        yield from gather(y)

        for v, p in self.initial.items():
            yield from gather(p)
            yield from idle(v)
        choices = [[(i, q) for q, i in row] for row in self.copies]
        pre, post = {}, {}
        for row, (u, v, a, b, _) in zip(self.copies, self.old.edges, strict=True):
            for _, i in row:
                x, y, *_ = self.edges[i]
                pre[i] = list(distribute(u, x))*a
                post[i] = list(gather(y))*b
        for j in trace:
            i, q = choices[j].pop()
            if q > 1:
                choices[j].append((i, q-1))
            yield from pre[i]
            yield i
            yield from post[i]
            yield from idle(self.old.edges[j][1])
        assert not any(choices)
        for v, p in self.target.items():
            yield from distribute(v, p)


def verify(s, edges, f):
    target = 0
    net = Completion(s, edges, target, f)
    net.check()
    tree = Split(net)
    tree.check(binary=True)
    path = shortest(s, edges, target)
    if path is None:
        return 0, len(tree.w), 0
    # 二つ目では、全個数を一周させて旧弧の使用回数を変える。
    loop = [i for i, (_, _, q) in enumerate(edges) for _ in range(sum(s)//q)]
    sizes = []
    for word in (path, path + loop):
        trace = list(net.complete(word))
        net.replay(trace)
        sizes.append(tree.replay(tree.lift(trace)))
    assert sizes[0] == sizes[1]
    return 1, len(tree.w), sizes[0]


if __name__ == "__main__":
    # 全個数四、三点の状態は高々十五なので F=16 で足りる。
    cases = []
    for qs in product((1, 2, 4), repeat=3):
        graph = [(i, (i+1) % 3, q) for i, q in enumerate(qs)]
        for zero in range(3):
            cases.append(verify(tuple(0 if v == zero else 2 for v in range(3)),
                                graph, 16))
    results, points, lengths = zip(*cases)
    print("cycles", len(cases), sum(results), max(points), max(lengths))
    # 本文の F をそのまま使う一例。
    print("full", *verify((2, 2, 0), [(0, 1, 2), (1, 2, 4), (2, 0, 1)], 512))
