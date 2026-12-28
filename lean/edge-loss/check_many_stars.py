"""ManyStars.md. Integer upper bounds and replays in the original game."""

from itertools import product
from random import Random

from check_odd_spider import fib
from check_mixed_spider import supplies
from check_two_stars import Local, predict


def capacity(r):
    return min(r, (r+1)//2)


def plan(n, sizes):
    q = 1+fib(n-1)
    assert n % 2 == 1 and n >= 3 and len(sizes) >= 2 and min(sizes) >= 2*q
    gains, costs = [], []
    budget = -2
    for i, size in enumerate(sizes):
        t, r = divmod(size-1, q)
        gains.append(t)
        budget += 1+r//2
        costs.append((q-(r+1)//2, i))
    for c, i in sorted(costs):
        if c > budget:
            break
        budget -= c
        gains[i] += 1

    # Supply the negative entries exactly, then fill the sum up to 2.
    caps = [capacity(s-q*j) for s, j in zip(sizes, gains)]
    assert sum(caps) == 2+budget
    net = [min(0, v) for v in caps]
    remaining = 2-sum(net)
    for i, v in enumerate(caps):
        if v > 0:
            net[i] = min(v, remaining)
            remaining -= net[i]
    assert not remaining
    return gains, net


def brute_cost(n, sizes):
    q = 1+fib(n-1)
    best = 0
    # No component of a feasible nonnegative vector can exceed the total bound.
    bound = (sum(sizes)-2)//q
    for gs in product(range(bound+1), repeat=len(sizes)):
        if sum(gs) <= best or sum(gs) > bound:
            continue
        if sum(capacity(s-q*j) for s, j in zip(sizes, gs)) >= 2:
            best = sum(gs)
    return best


class Hub(Local):
    def __init__(self, n, first, arms):
        self.x = (-1-first, 0)
        self.z = (-1-arms, 0)
        self.size = [n]*arms
        self.ops = []
        self.jump = lambda a, b, c: self.ops.append((a, b, c))

    def transfer(self, a, b):
        self.jump(self.z if a is None else (a, 1), self.x, (b, 1))

    def finish(self, a, first):
        if a is not None:
            super().finish(a, first)


def play(n, sizes):
    gs, net = plan(n, sizes)
    total = sum(sizes)
    stars, home = [], []
    z = (-1-total, 0)
    special = net.index(min(net))
    pegs = {z}
    for s in sizes:
        g = Hub(n, len(home), total)
        home.extend([g.x]*s)
        pegs.add(g.x)
        stars.append(g)
    pegs.update((a, j) for a in range(total) for j in range(1, n+1))
    pegs.remove((sum(sizes[:special]), n))
    legal = set(pegs) | {(sum(sizes[:special]), n)}

    def adjacent(a, b):
        if a == z or b == z:
            return a != b and a[1] == b[1] == 0
        if a[1] and b[1]:
            return a[0] == b[0] and abs(a[1]-b[1]) == 1
        if not a[1]:
            a, b = b, a
        return a[1] == 1 and b == home[a[0]]

    def replay(ops):
        for a, b, c in ops:
            assert a in pegs and b in pegs and c not in pegs and c in legal
            assert adjacent(a, b) and adjacent(b, c)
            pegs.symmetric_difference_update((a, b, c))

    donations, start, rest = [], [], []
    y = 1+fib(n-3)
    w = fib(n-1)-y
    for i, (g, s, j, t) in enumerate(zip(stars, sizes, gs, net)):
        first = sum(sizes[:i])
        unused = list(reversed(range(first, first+s)))
        if i == special:
            a = unused.pop()
            for p in range(n, 1, -2):
                g.outward(a, p)
            g.transfer(None, a)
            replay(g.ops)
            g.ops = []
        else:
            for r in range(max(1, t)):
                if r:
                    a = unused.pop()
                    g.send(a)
                    g.finish(a, 4)
                b = unused.pop()
                g.jump((b, 1), g.x, z)
                g.finish(b, 3)
                if t <= 0:
                    start.append(g)
                else:
                    donations.append(g.ops)
                    g.ops = []

        need = max(0, 1-t)
        for a in range(j):
            take = min(need, y)
            need -= take
            target = unused.pop()
            ds = [unused.pop() for _ in range(y-take)]+[None]*take
            us = [unused.pop() for _ in range(w)]
            order = supplies(n, ds, us)
            assert not ds and not us
            g.group(target, order, unused if a == j-1 else [])
            if a == j-1:
                unused = []
        assert not need and not unused
        rest.append(g)
    assert z not in pegs
    for g in start:
        stop = next(i+1 for i, op in enumerate(g.ops) if op[0] == z)
        replay(g.ops[:stop])
        g.ops = g.ops[stop:]
        assert z not in pegs
    donors = [g for i, g in enumerate(rest) if i != special and net[i] > 0]
    for g in rest:
        if g in donors:
            continue
        for op in g.ops:
            if op[0] == z:
                replay(donations.pop(0))
            replay([op])
    assert len(donations) == 1
    replay(donations[0])
    for g in donors:
        replay(g.ops)
    assert all(g.x not in pegs for g in stars) and z in pegs
    assert not any((a, p+1) in pegs for a, p in pegs if p)
    score = n//2*total+2+sum(gs)
    assert len(pegs) == score
    return len(legal)-1-score


def check():
    cases = comparisons = steps = 0
    for n in (3, 5, 7):
        q = 1+fib(n-1)
        for count in (2, 3, 4):
            for sizes in product(range(2*q, 3*q), repeat=count):
                gs, net = plan(n, sizes)
                if count <= 3:
                    assert sum(gs) == brute_cost(n, sizes)
                    comparisons += 1
                if count == 2:
                    assert predict(n, *sizes)[0] == n//2*sum(sizes)+2+sum(gs)
                steps += play(n, sizes)
                cases += 1
    print("residues", cases, comparisons, steps)
    sizes_checked = count = 0
    rng = Random(2844)
    for n in range(3, 14, 2):
        q = 1+fib(n-1)
        for _ in range(80):
            sizes = [rng.randrange(2*q, 6*q) for _ in range(rng.randrange(2, 13))]
            count += play(n, sizes)
            sizes_checked += 1
    print("random", sizes_checked, count)
    for n in range(3, 26, 2):
        q = 1+fib(n-1)
        tab = [1-r+(q*(1+r//2)-2)//(q-(r+1)//2) for r in range(q)]
        assert max(tab) == 1
        assert all(any(tab[i] != tab[(i+j) % q] for i in range(q))
                   for j in range(1, q) if q % j == 0)
        print("period", n, q, max(tab)-min(tab))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    check()
