"""Independent exact searches and constructive replays for OddSpider.md."""

from functools import cache
from itertools import combinations_with_replacement as multisets


def fib(t):
    a, b = 0, 1
    for _ in range(t):
        a, b = b, a+b
    return a


def predict(ks):
    s = len(ks)

    def z(u):
        i = 0
        for k in sorted(ks):
            u -= 1+fib(2*k)
            if u < 0:
                break
            i += 1
        return i

    return sum(ks)+max(1, z(s)), sum(ks)+1+z(s-2)


def brute(ks, lengths=False):
    n = 1
    edges = []
    for k in ks:
        length = k if lengths else 2*k+1
        p = tuple(range(n, n+length))
        edges.extend(zip((0,)+p, p))
        n += length
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    jumps = [(1 << a | 1 << b | 1 << c, 1 << a | 1 << b)
             for b in range(n) for a in adj[b] for c in adj[b] if a != c]

    @cache
    def go(mask):
        answer = 0
        for flip, pair in jumps:
            if mask & flip == pair:
                answer = max(answer, go(mask ^ flip))
        return answer or mask.bit_count()

    scores = [go((1 << n)-1-(1 << i)) for i in range(n)]
    size = go.cache_info().currsize
    go.cache_clear()
    return scores[0], max(scores), size


class Replay:
    """A set of pairs (arm, position). The centre has its own label."""
    x = (-1, 0)

    def __init__(self, ks, special):
        self.ks = ks
        self.size = [2*k+1 for k in ks]
        self.pegs = {(i, j) for i, n in enumerate(self.size) for j in range(1, n+1)}
        self.pegs.add(self.x)
        self.pegs.remove(self.x if special is None else (special, self.size[special]))
        self.count = 0

    def adjacent(self, a, b):
        if a == self.x or b == self.x:
            return a[1]+b[1] == 1 and min(a[1], b[1]) == 0
        return a[0] == b[0] and abs(a[1]-b[1]) == 1

    def jump(self, a, b, c):
        assert c == self.x or 0 <= c[0] < len(self.ks) and 1 <= c[1] <= self.size[c[0]]
        assert a in self.pegs and b in self.pegs and c not in self.pegs
        assert self.adjacent(a, b) and self.adjacent(b, c)
        self.pegs.symmetric_difference_update((a, b, c))
        self.count += 1

    def check(self, target):
        assert len(self.pegs) == target, (self.ks, target, len(self.pegs))
        assert not any((i, j+1) in self.pegs or j == 1 and self.x in self.pegs
                       for i, j in self.pegs if j)
        return self.count

    def transfer(self, a, b):
        self.jump((a, 1), self.x, (b, 1))

    def send(self, a):
        self.jump((a, 2), (a, 1), self.x)

    def inward(self, a, j):
        self.jump((a, j), (a, j-1), (a, j-2))

    def outward(self, a, j):
        self.jump((a, j-2), (a, j-1), (a, j))

    def finish(self, a, first):
        for j in range(first, self.size[a]+1, 2):
            self.inward(a, j)

    def bonus_centre(self, arms):
        # Keep a single full arm between successive groups.
        while len(arms) > 1:
            t = 3 if len(arms) % 2 else 4
            group, arms = arms[:t], arms[t:]
            a, b, c = group[:3]
            self.send(a)
            self.transfer(b, a)
            self.send(c)
            if t == 4:
                d = group[3]
                self.transfer(d, b)
                self.send(b)
                self.transfer(a, d)
            else:
                self.transfer(a, b)
            for j in group:
                if j != group[-1 if t == 4 else 1]:
                    self.finish(j, 4)
            arms.append(group[-1 if t == 4 else 1])
        self.send(arms[0])
        self.finish(arms[0], 4)

    def group(self, a, supplies, extra):
        # Start: one transfer to a, optionally relayed through extra arms.
        b = donor = supplies.pop()
        for j in extra:
            self.send(j)
            self.transfer(b, j)
            b = j
        self.send(a)
        self.transfer(b, a)

        def fill(j):
            if j == 1:
                u, v = supplies.pop(), supplies.pop()
                self.send(u)
                self.transfer(v, a)
                self.finish(u, 4)
                self.finish(v, 3)
            elif j == 2:
                u = supplies.pop()
                self.send(u)
                self.jump(self.x, (a, 1), (a, 2))
                self.finish(u, 4)
                fill(1)
            else:
                self.outward(a, j)
                fill(j-2)
                fill(j-1)

        self.finish(donor, 3)
        for j in extra:
            self.finish(j, 4)
        for i in range(4, self.size[a], 2):
            for j in range(2, i-2, 2):
                fill(j)
            self.inward(a, i)
            for j in range(i-1, 1, -2):
                self.outward(a, j)
            fill(1)
        assert not supplies


def replay(ks, free):
    arms = sorted(range(len(ks)), key=ks.__getitem__)
    v = None
    if free:
        v, w = arms.pop(), arms.pop()
    targets, donors = [], []
    remaining = len(arms)
    while arms and fib(2*ks[arms[0]])+1 <= remaining:
        t = arms.pop(0)
        targets.append(t)
        remaining -= fib(2*ks[t])+1
    if not targets:
        v = None
        arms = list(range(len(ks)))
    r = Replay(ks, v)
    if not targets:
        r.bonus_centre(arms)
    else:
        if free:
            for j in range(r.size[v], 1, -2):
                r.outward(v, j)
            r.transfer(w, v)
            r.finish(w, 3)
        for i in range(len(targets)):
            m = fib(2*ks[targets[i]])
            donors.append(arms[:m])
            arms = arms[m:]
        for i, t in enumerate(targets):
            r.group(t, donors[i], arms if i == 0 else [])
    return r.check(predict(ks)[free])


def check():
    cnt = states = sep = 0
    for s in range(3, 9):
        for ks in multisets(range(1, 8), s):
            if sum(2*k+1 for k in ks) > 24:
                continue
            x, f, h = brute(ks)
            assert (x, f) == predict(ks), (ks, x, f, predict(ks))
            cnt += 1
            states += h
            sep += x < f
    print("cases", cnt, "states", states, "different", sep)
    replays = moves = 0
    for s in range(3, 13):
        for ks in multisets(range(1, 5), s):
            for free in False, True:
                moves += replay(ks, free)
                replays += 1
    print("replays", replays, "moves", moves)
    for k in range(1, 12):
        m = 1+fib(2*k)
        count = replay([k]*m+[k+1]*2, True)
        print(k, m, count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    check()
