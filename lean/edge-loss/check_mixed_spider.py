"""All lengths at least six. Exact checks and legal plays for MixedSpider.md."""

from collections import deque
from itertools import combinations_with_replacement
from random import Random

from check_odd_spider import Replay, brute, fib


def prices(n):
    y = 1+fib(n-3)
    z = fib(n-1)-y
    return 1+y+z, 2+2*z-y, y, z


def credit(odd, capacity, balance):
    result = min(-1, balance//3)
    if balance == 3*result+1:
        result -= 1
    for i in range(len(odd)+1):
        if capacity < 0 or balance < 0:
            break
        if balance != 1:
            result = i
        if i < len(odd):
            q, r, _, _ = prices(odd[i])
            capacity -= q
            balance -= r
    return result


def predict(lengths):
    assert len(lengths) >= 3 and min(lengths) >= 6
    odd = sorted(i for i in lengths if i % 2)
    even = [i for i in lengths if i % 2 == 0]
    o, e = len(odd), len(even)
    s, balance = o+e, 2*o-e
    k = sum(i//2 for i in lengths)
    c = credit(odd, s, balance)
    if o >= 3*e+2 and all(i == 6 for i in even):
        c = max(c, 1)
    if balance <= 0:
        f = (balance+2)//3
    elif (e, o) == (1, 2):
        f = 0
    else:
        f = 1+credit(odd, s-2, balance-1)
    assert f >= c, (lengths, c, f)
    return k+c, k+f


class Game(Replay):
    def __init__(self, ns, hole=None):
        super().__init__([n//2 for n in ns], None)
        self.size = list(ns)
        for i, n in enumerate(ns):
            if not n % 2:
                self.pegs.remove((i, n+1))
        if hole is not None:
            self.pegs.add(self.x)
            self.pegs.remove(hole)

    def left(self, i):
        self.jump(self.x, (i, 1), (i, 2))

    def relay(self, initial, spare):
        b = initial
        for u in spare:
            self.send(u)
            self.transfer(b, u)
            b = u
        return b

    def sixes(self, even, odd):
        spare = odd[3*len(even)+1:]
        odd = odd[:3*len(even)+1]
        assert spare
        last = self.relay(even[0], spare)
        for i, j in zip(even, even[1:]+[last]):
            self.inward(i, 3)
            self.send(odd.pop())
            self.left(i)
            self.send(odd.pop())
            self.transfer(j, i)
            self.inward(i, 5)
            self.outward(i, 4)
            self.send(odd.pop())
            self.left(i)
        self.send(odd.pop())
        assert not odd
        for i, n in enumerate(self.size):
            if n % 2:
                self.finish(i, 4)


# Record the order of U- and D-suppliers expected by Replay.group.
def supplies(n, ds, us):
    seq = [ds.pop()]

    def fill(j):
        if j == 1:
            seq.extend((us.pop(), ds.pop()))
        elif j == 2:
            seq.append(us.pop())
            fill(1)
        else:
            fill(j-2)
            fill(j-1)

    for i in range(4, n, 2):
        for j in range(2, i-2, 2):
            fill(j)
        fill(1)
    return seq[::-1]


def replay(ns, free):
    s = len(ns)
    odd = sorted((i for i, n in enumerate(ns) if n % 2), key=ns.__getitem__)
    even = [i for i, n in enumerate(ns) if not n % 2]
    o, e = len(odd), len(even)
    p = 2*o-e
    c, f = predict(ns)
    if free and c == f:
        return replay(ns, False)
    target = f if free else c
    gain = target-sum(n//2 for n in ns)
    game = Game(ns)
    special = 0
    if not free and gain > credit([ns[i] for i in odd], s, p):
        if not e:
            game.bonus_centre(odd)
        else:
            game.sixes(even, odd)
        return game.check(target)
    if free and p <= 0:
        rest = (-p) % 3
        if rest:
            i = even.pop()
            if rest == 1:
                game = Game(ns, (i, 2))
                game.left(i)
                game.finish(i, 3)
            else:
                j = even.pop()
                game = Game(ns, (i, ns[i]-2))
                game.inward(i, ns[i])
                for t in range(ns[i]-1, 1, -2):
                    game.outward(i, t)
                game.transfer(j, i)
                game.finish(j, 3)
    if free and p > 0:
        assert gain > 0
        i = odd.pop()
        game = Game(ns, (i, ns[i]))
        for t in range(ns[i], 1, -2):
            game.outward(i, t)
        special = 1
        gain -= 1

    boosted = [odd.pop(0) for _ in range(max(0, gain))]
    lost = [even.pop() for _ in range(max(0, -gain))]
    y = special+sum(prices(ns[i])[2] for i in boosted)
    z = sum(prices(ns[i])[3] for i in boosted)
    a = len(even)-y
    if a < 0:
        even.extend(odd.pop() for _ in range(-a))
    elif a % 2:
        even.append(odd.pop())
    triples = (len(even)-y)//2
    ds = even
    us = lost+odd
    spare = [us.pop() for _ in range(len(us)-z-triples)]
    if special:
        j = ds.pop()
        game.transfer(j, i)
        if not triples and not boosted and spare:
            assert len(spare) >= 2
            game.inward(j, 3)
            k = game.relay(j, spare[:-1])
            game.send(spare[-1])
            game.transfer(k, j)
            for u in spare:
                game.finish(u, 4)
            spare = []
            game.finish(j, 5)
        else:
            game.finish(j, 3)
    for i in boosted:
        game.group(i, supplies(ns[i], ds, us), spare)
        spare = []
    for _ in range(triples):
        a, b, t = ds.pop(), ds.pop(), us.pop()
        donor = game.relay(b, spare)
        game.send(a)
        game.transfer(donor, a)
        game.send(t)
        game.left(a)
        game.finish(a, 3)
        game.finish(b, 3)
        game.finish(t, 4)
        for u in spare:
            game.finish(u, 4)
        spare = []
    assert not ds and not us and not spare
    return game.check(target)



def boundary(n):
    k, odd = divmod(n, 2)
    mask = (1 << n)-1
    state = (mask, '', 0)
    seen = {state}
    todo = deque([state])
    rows = set()
    bound = k+(1 if odd else 3)
    while todo:
        m, w, cost = todo.popleft()
        a = w.count('C')-w.count('D')
        if not m & (m >> 1) and m.bit_count() == k:
            rows.add((a, cost+ k-n, m & 1, w))

        def add(t, j=1, op=''):
            val = (t, w+op, cost+j)
            if cost+j <= bound and val not in seen:
                seen.add(val)
                todo.append(val)

        if m & 1:
            add(m-1, 2, 'D')
            if m & 2:
                add(m-3, 0, 'U')
            else:
                add(m+1, 2, 'L')
        else:
            add(m+1, 0, 'C')
        for i in range(n-2):
            if m >> i & 7 in (3, 6):
                add(m ^ (7 << i))
    if odd:
        assert min(a for a, _, _, _ in rows) == 0
        assert all(t in (-2, 0) for _, t, _, _ in rows)
        assert {(t, w) for a, t, _, w in rows if a == 0} == {
            (-2, 'U'), (0, 'DCU'), (0, 'UCD')}
    else:
        assert min(a for a, _, _, _ in rows) == -1
        assert all(t in (1, 3) for _, t, _, _ in rows)
        assert {(t, w) for a, t, _, w in rows if a == -1} == {
            (1, 'D'), (3, 'DCD'), (3, 'DDC')}
    print("base", n, len(seen), len(rows))


def check():
    for n in (6, 7, 8, 9, 10, 12):
        boundary(n)
    cases = states = 0
    for s in (3, 4):
        for ns in combinations_with_replacement(range(6, 17), s):
            if sum(ns) > 28:
                continue
            x, f, count = brute(ns, lengths=True)
            assert (x, f) == predict(ns), (ns, x, f)
            cases += 1
            states += count
    print("direct", cases, states)
    count = moves = 0
    def run(ns):
        nonlocal count, moves
        for free in (False, True):
            moves += replay(ns, free)
            count += 1

    for e in range(90):
        for o in range(max(0, 3-e), 60):
            for i in (6, 8):
                for j in (7, 9):
                    run([i]*e + [j]*o)
    rng = Random(2813)
    for _ in range(2500):
        run([rng.randrange(6, 20) for _ in range(rng.randrange(3, 170))])
    for n in range(7, 22, 2):
        q, r, y, z = prices(n)
        assert q == y+z+1 and r == 2+2*z-y
        for i in (-1, 0, 1, 2):
            run([6]*y + [n]*(z+1+i))
            run([8]*(y+i) + [n]*(z+1))
    print("replays", count, moves)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    check()
