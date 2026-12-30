"""DyadicCapacity.md の容量と指定回数の検算。Python 3.12。"""

from collections import Counter
from itertools import product

from check_dyadic_counts import Completion, Net, Split, shortest


def verify(net, events, cap):
    state = Counter(net.s)
    remaining = [f for *_, f in net.edges]
    steps, peak = 0, 1
    for j in events:
        u, v, a, b, _ = net.edges[j]
        assert remaining[j] > 0 and state[u] >= a
        state[u] -= a
        state[v] += b
        remaining[j] -= 1
        peak = max(peak, state[v])
        if cap is not None:
            assert peak <= cap
        steps += 1
    assert state == Counter(net.t) and not any(remaining)
    return steps, peak


class Storage(Net):
    """各点を桁の列にし、計算後の調整に使う道を付ける。"""

    def __init__(self, old):
        super().__init__()
        self.old = old
        self.cells, self.entry, self.exit = [], [], []
        self.inc, self.out = [], []
        self.up, self.down, self.copy = {}, {}, []
        self.pump, self.limit = {}, []
        total = 2 * sum(old.w[v] for v in old.s)
        goal, = old.t
        self.goal = goal
        assert total == 2*old.w[goal]
        self.b = self.point(total)
        self.final = self.point(2*total)
        self.s.add(self.b)
        self.t.add(self.final)
        incoming, outgoing = Counter(), Counter()
        for u, v, a, b, count in old.edges:
            incoming[v] += b*count
            outgoing[u] += a*count
        for v, w in enumerate(old.w):
            # 二分木を加えた後も重みが整数になるよう、最初から二倍する。
            d = 2*w
            assert d <= total and total % d == 0
            row = [self.point(d << j) for j in range((total//d).bit_length())]
            self.cells.append(row)
            if v in old.s:
                self.s.add(row[0])
            p, r = self.point(d), self.point(d)
            self.entry.append(p)
            self.exit.append(r)
            self.inc.append(self.unit(p, row[0], incoming[v]))
            self.out.append(self.unit(row[0], r, outgoing[v]))
            k = incoming[v] + outgoing[v] + 1
            self.limit.append(k)
            for j in range(len(row)-1):
                self.up[v, j] = self.move(row[j], row[j+1], k)
                self.down[v, j] = self.move(row[j+1], row[j], k)
                self.pump[v, j] = self.return_path(row[j+1])
        for u, v, _, _, count in old.edges:
            self.copy.append(self.move(self.exit[u], self.entry[v], count))
        self.end = (*self.unit(self.cells[goal][0], self.b, 1),
                    self.move(self.b, self.final, 1))

    def unit(self, u, v, count):
        assert self.w[u] == self.w[v] and self.w[u] >= 4
        a = self.point(self.w[u]//2)
        return self.move(u, a, count), self.move(a, v, count)

    def return_path(self, endpoint):
        a = b = self.final
        count = 1
        route = []
        while self.w[a] > self.w[endpoint]:
            weight = self.w[a]//2
            if weight == self.w[endpoint]:
                x = y = endpoint
            else:
                x, y = self.point(weight), self.point(weight)
            route.append((self.move(a, x, count), self.move(y, b, count)))
            a, b, count = x, y, 2*count
        assert route
        return route

    def lift(self, old_word):
        up, down = Counter(), Counter()
        # 各一個の出入りの後の繰上げまたは繰下げを、桁ごとの値で追う。
        digits = [[int(v in self.old.s)] + [0]*(len(row)-1)
                  for v, row in enumerate(self.cells)]
        for action in old_word:
            u, v, a, b, _ = self.old.edges[action]
            for _ in range(a):
                row = digits[u]
                first = row.index(1)
                for j in reversed(range(first)):
                    assert row[j] == 0
                    row[j+1] -= 1
                    row[j] += 2
                    down[u, j] += 1
                    yield self.down[u, j]
                row[0] -= 1
                yield from self.out[u]
            yield self.copy[action]
            for _ in range(b):
                row = digits[v]
                yield from self.inc[v]
                row[0] += 1
                j = 0
                while row[j] == 2:
                    assert j+1 < len(row)
                    row[j] = 0
                    row[j+1] += 1
                    up[v, j] += 1
                    yield self.up[v, j]
                    j += 1
        assert up == down
        assert sum(sum(row) for row in digits) == digits[self.goal][0] == 1
        yield from self.end

        def pump(route, key, extra, index=0):
            go, back = route[index]
            yield go
            if index+1 < len(route):
                yield from pump(route, key, extra, index+1)
                yield from pump(route, key, 0, index+1)
            else:
                for _ in range(extra):
                    yield self.down[key]
                    yield self.up[key]
            yield back

        for key, route in self.pump.items():
            gap = self.limit[key[0]] - up[key]
            assert gap > 0
            yield from pump(route, key, gap)
        self.adjust = sum(self.limit[key[0]] - up[key] for key in self.pump)


def trial(s, qs, full):
    edges = [(i, (i+1) % 3, q) for i, q in enumerate(qs)]
    path = shortest(s, edges, 0)
    old = Completion(s, edges, 0, 16)
    net = Storage(old)
    net.check()
    if path is None:
        return None
    old_word = list(old.complete(path))
    _, before = verify(old, old_word, None)
    word = list(net.lift(old_word))
    steps, peak = verify(net, word, 2)
    assert peak == 2
    if full:
        tree = Split(net)
        tree.check(binary=True)
        length, peak = verify(tree, tree.lift(word), 2)
        assert peak == 2
        print("tree", len(tree.w), len(tree.edges), length)
    return before, len(net.w), steps, net.adjust


if __name__ == "__main__":
    stats = []
    for qs in product((1, 2, 4), repeat=3):
        for zero in range(3):
            s = tuple(0 if v == zero else 2 for v in range(3))
            result = trial(s, qs, qs == (2, 4, 1) and zero == 2)
            if result is not None:
                stats.append(result)
    print("storage", len(stats), *(max(values) for values in zip(*stats)))
