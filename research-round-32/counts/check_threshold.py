"""Threshold.md: counters, post-acceptance padding and binary records.

No solver. Test reachability directly before padding, and check ranks by
sparse elimination modulo two (full rank implies full real column rank).
"""
from collections import Counter, defaultdict
from itertools import product


class Net:
    def __init__(self):
        self.rules = {}
        self.initial = Counter()
        self.final = Counter()
        self.counts = Counter()

    def rule(self, name, source, *targets):
        assert name not in self.rules and source not in targets
        assert len(set(targets)) == len(targets) in (1, 2)
        self.rules[name] = source, targets

    def fire(self, marking, name):
        source, targets = self.rules[name]
        amount = 3 - len(targets)
        assert marking[source] >= amount
        marking[source] -= amount
        marking.update(targets)
        assert all(marking[t] <= 2 for t in targets)

    def check(self, word, recorded=False):
        assert Counter(word) == self.counts
        assert self.rules.keys() == self.counts.keys()
        current = self.initial.copy()
        amounts = {}
        for name in word:
            p, out = self.rules[name]
            m = 3 - len(out)
            assert amounts.setdefault(p, m) == m
            self.fire(current, name)
        assert current == self.final
        if recorded:
            assert self.initial.total() == 1 and not self.initial & self.final
            assert max(self.final.values()) == 1
            pivots = {}
            index = {}
            for p, out in self.rules.values():
                col = 0
                for v in (*out, p) if len(out) == 2 else out:
                    col ^= 1 << index.setdefault(v, len(index))
                while col and col.bit_length() in pivots:
                    col ^= pivots[col.bit_length()]
                assert col
                pivots[col.bit_length()] = col
            assert len(pivots) == len(self.rules)


def build(memory, table, start):
    g = Net()
    cells = {start: 1}
    g.initial[start] = 1
    for i, b in enumerate(memory, 1):
        g.initial["B", i, b] = 1
    for cmd, (out, nxt) in table.items():
        (i, _), b = cmd
        here, gate, after = ("B", i, b), ("G", cmd), ("R", cmd)
        g.rule((cmd, 0), cmd[0], here, gate)
        g.rule((cmd, 1), here, gate)
        g.rule((cmd, 2), gate, after)
        g.rule((cmd, 3), after, ("B", i, out), nxt)
        cells[here] = cells[gate] = cells[after] = cells[cmd[0]] = i
        cells.setdefault(nxt, nxt[0])
        cells.setdefault(("B", i, out), i)
    return g, cells


def direct(g, goal):
    # No capacity bound or counts used. There must be at most one non-dead
    # branch at every step, even with this relaxation.
    def moves(x):
        for a, (p, out) in g.rules.items():
            if x[p] >= 3 - len(out):
                y = x.copy()
                y[p] -= 3 - len(out)
                y.update(out)
                assert max(y.values()) <= 2
                yield a, y

    state = g.initial
    word, dead = [], 0
    while not state[goal]:
        assert len(word) < 10000
        options = [(a, y) for a, y in moves(state)]
        alive = [(a, y) for a, y in options if y[goal] or next(moves(y), None)]
        dead += len(options) - len(alive)
        assert len(alive) <= 1
        if not alive:
            return None, dead
        a, state = alive[0]
        word.append(a)
    assert next(moves(state), None) is None
    return word, dead


def record(g, word):
    # Start by distributing the old initial units from a fresh source.
    places = list(reversed(g.initial))
    assert len(places) >= 2 and max(g.initial.values()) == 1
    starters = []
    for j in range(len(places) - 1):
        t = ("start", j)
        target = ("init", j + 1) if j + 2 < len(places) else places[-1]
        g.rule(t, ("init", j), places[j], target)
        starters.append(t)
        g.counts[t] = 1
    g.initial = Counter({("init", 0): 1})
    g.check(starters + word)

    h = Net()
    h.initial, h.final = g.initial.copy(), g.final.copy()
    for a, (p, out) in g.rules.items():
        d, z = ("hold", a), ("L", a, 0)
        if len(out) == 2:
            h.rule((a, 0), p, z, d)
            h.rule((a, 1), d, *out)
        else:
            h.rule((a, 0), p, d)
            h.rule((a, 1), d, z, *out)
        f = g.counts[a]
        h.counts[a, 0] = h.counts[a, 1] = f
        for j in range(f.bit_length()):
            if f >> j & 1:
                h.final["L", a, j] = 1
            if j:
                h.rule((a, j + 1), ("L", a, j - 1), ("L", a, j))
                h.counts[a, j + 1] = f >> j

    result, used = [], Counter()
    for a in starters + word:
        result.extend([(a, 0), (a, 1)])
        used[a] += 1
        f = used[a]
        for j in range(1, (f & -f).bit_length()):
            result.append((a, j + 1))
    assert [a for a, i in result if not i and a not in starters] == word
    h.check(result, recorded=True)
    return len(h.rules)


def counter(k):
    finish, start = (1, "done"), (1, 1)
    table, expected = {}, Counter()
    for i, c, b in product(range(1, k + 1), range(2), range(2)):
        n = 2 ** (k-i) if c else 2 ** (k-1) - 2 ** (k-i)
        if not n:
            continue
        cmd = ((i, c), b)
        nxt = (i+1, b*c) if i < k else (finish if c*b else start)
        table[cmd] = (b ^ c, nxt)
        for j in range(4):
            expected[cmd, j] = n
    g, _ = build([0] * k, table, start)
    g.final = g.initial.copy()
    del g.final[start]
    g.final[finish] = 1
    g.counts = expected
    word, dead = direct(g, finish)
    g.check(word)
    bits = [cmd[1] for cmd, j in word if not j]
    assert bits == [(a >> i) & 1 for a in range(2**k) for i in range(k)]
    print("counter", k, len(word), dead, len(g.rules), record(g, word))


def pad(g, cells, accept, word, limit):
    # Attach the local supply walk. Prescribe all counts BEFORE execution.
    assert cells[accept] == 1
    machine = list(g.rules)
    g.counts = Counter({a: limit for a in machine})
    g.rule("accept", accept, ("Z", 1), "end")
    g.counts["accept"] = 1
    g.final.update([("Z", 1), "end"])
    old = set(cells)
    supply, disposal = Counter(), Counter()
    consumption = Counter()
    produces = g.initial.copy()
    size = defaultdict(lambda: 1)
    for a, (p, out) in g.rules.items():
        size[p] = 3 - len(out)
        consumption[p] += size[p] * g.counts[a]
        for v in out:
            produces[v] += g.counts[a]
    for v in old:
        supply[v] = consumption[v] + (-produces[v]) % size[v]
        disposal[v] = (produces[v] + supply[v] - consumption[v]) // size[v]

    def discard(tag, v, n):
        a, b = ("a", tag), ("b", tag)
        g.initial[a] = g.final[a] = 1
        g.rule((tag, 0), v, a, b)
        g.rule((tag, 1), a, b)
        g.rule((tag, 2), b, a)
        for j in range(3):
            g.counts[tag, j] = n

    trips = Counter()
    for v in cells:
        if supply[v]:
            z, y, w = ("Z", cells[v]), ("Y", v), ("W", v)
            g.rule(("s", v, 0), z, y, w)
            g.rule(("s", v, 1), y, z, w)
            g.rule(("s", v, 2), w, v)
            for j in range(3):
                g.counts["s", v, j] = supply[v]
            for i in range(1, cells[v]):
                trips[i, i+1] += supply[v]
                trips[i+1, i] += supply[v]
        if disposal[v]:
            p = v
            if size[v] == 2:
                p = ("dump", v)
                g.rule(("drop", v), v, p)
                g.counts["drop", v] = disposal[v]
            discard(("sink", v), p, disposal[v])
    for (i, j), count in trips.items():
        a = ("walk", i, j)
        g.rule(a, ("Z", i), ("Z", j), ("out", a))
        g.counts[a] = count
        discard(a, ("out", a), count)

    state = g.initial.copy()
    result = []

    def take(a):
        g.fire(state, a)
        result.append(a)

    def walk(i, j):
        a = ("walk", i, j)
        take(a)
        for k in range(3):
            take((a, k))

    def topup(v):
        for i in range(1, cells[v]):
            walk(i, i+1)
        for j in range(3):
            take(("s", v, j))
        for i in range(cells[v], 1, -1):
            walk(i, i-1)
        supply[v] -= 1
        assert supply[v] >= 0

    def drain(v):
        while state[v] >= size[v]:
            if size[v] == 2:
                take(("drop", v))
            for j in range(3):
                take((("sink", v), j))

    for a in word:
        take(a)
    take("accept")
    for v in cells:
        drain(v)
    remaining = g.counts - Counter(word)
    for a in machine:
        n = remaining[a]
        p, out = g.rules[a]
        for _ in range(n):
            while state[p] < size[p]:
                topup(p)
            take(a)
            for v in out:
                drain(v)
    for v in cells:
        while supply[v]:
            topup(v)
            drain(v)
    g.check(result)
    return len(result), record(g, result)


def machines():
    yes = (1, "yes")
    no = (1, "no")
    start = (1, 0)
    win = fail = longest = width = 0
    for bits in product(range(2), repeat=4):
        for memory in product(range(2), repeat=2):
            # First visit chooses the next control state by the first bit,
            # then the second step tests the table row and second bit.
            table = {((1, 0), b): (1-b, (2, b)) for b in (0, 1)}
            for q, b in product(range(2), repeat=2):
                table[(2, q), b] = (q, yes if bits[2*q+b] else no)
            g, cells = build(memory, table, start)
            word, _ = direct(g, yes)
            if bits[2*memory[0] + memory[1]]:
                assert word is not None
                length, cols = pad(g, cells, yes, word, 4)
                longest = max(longest, length)
                width = max(width, cols)
                win += 1
            else:
                assert word is None
                fail += 1
    print("tables", win, fail, longest, width)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    for length in range(2, 8):
        counter(length)
    machines()
