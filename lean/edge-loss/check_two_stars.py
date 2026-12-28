"""Two branching vertices: direct play and legal witnesses for every residue pair."""
from collections import Counter
from functools import cache
from itertools import product

from check_odd_spider import Replay, fib



def solve(n, sx, sy):
    assert n % 2 == 1 and n >= 3
    # The first three bits are x,z,y and then come all the arms.
    size = 3+n*(sx+sy)
    edges = [(0, 1), (1, 2)]
    for arm in range(sx+sy):
        start = 3+n*arm
        path = [0 if arm < sx else 2]+list(range(start, start+n))
        edges.extend(zip(path, path[1:]))
    adj = [set() for _ in range(size)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    jumps = [(1 << i | 1 << j | 1 << k, 1 << i | 1 << j)
             for j in range(size) for i in adj[j] for k in adj[j] if i != k]
    arms = (1 << n)-1

    def canonical(m):
        out = m & 7
        for start, count in ((3, sx), (3+n*sx, sy)):
            rows = sorted((m >> (start+n*i)) & arms for i in range(count))
            out |= sum(v << (start+n*i) for i, v in enumerate(rows))
        return out

    @cache
    def go(m):
        best = -1
        for a, b in jumps:
            if m & a == b:
                best = max(best, go(canonical(m ^ a)))
        return best if best >= 0 else m.bit_count()

    scores = [go(canonical((1 << size)-1-(1 << i))) for i in range(size)]
    states = go.cache_info().currsize
    go.cache_clear()
    return max(scores), states


def predict(n, sx, sy):
    q = 1+fib(n-1)
    a, b = sorted((sx, sy), key=lambda t: (t-1) % q, reverse=True)
    tx, x = divmod(a-1, q)
    ty, y = divmod(b-1, q)
    d = q-x if 2*x+y >= 2*q else 0
    return n//2*(a+b)+2+tx+ty+int(d > 0), d


class Board:
    z = (-3, 0)

    def __init__(self, n, a, b):
        self.n = n
        self.home = [(-1, 0)]*a + [(-2, 0)]*b
        self.pegs = {(i, j) for i in range(a+b) for j in range(1, n+1)}
        self.pegs.update([self.z, self.home[0], self.home[-1]])
        self.pegs.remove((0, n))
        self.moves = 0

    def adjacent(self, a, b):
        if a[1] and b[1]:
            return a[0] == b[0] and abs(a[1]-b[1]) == 1
        if not (a[1] or b[1]):
            return (a == self.z) != (b == self.z)
        if not a[1]:
            a, b = b, a
        return a[1] == 1 and self.home[a[0]] == b

    def jump(self, a, b, c):
        assert c == self.z or c in ((-1, 0), (-2, 0)) or (
            0 <= c[0] < len(self.home) and 1 <= c[1] <= self.n)
        assert a in self.pegs and b in self.pegs and c not in self.pegs
        assert self.adjacent(a, b) and self.adjacent(b, c)
        self.pegs.symmetric_difference_update((a, b, c))
        self.moves += 1

    def check(self, score):
        assert len(self.pegs) == score and self.z in self.pegs
        assert (-1, 0) not in self.pegs and (-2, 0) not in self.pegs
        assert not any((i, j+1) in self.pegs for i, j in self.pegs if i >= 0)
        return self.moves


class Local(Replay):
    def __init__(self, board, start):
        self.board = board
        self.size = [board.n]*len(board.home)
        self.x, self.z = board.home[start], board.z
        self.jump = board.jump

    def finish_set(self, pool, q):
        count = len(pool)//q
        if not count:
            assert len(pool) >= 3
            a, b, c, *spare = pool
            last = b
            for j in spare+[a]:
                self.send(j)
                self.transfer(last, j)
                last = j
            self.send(c)
            self.jump(self.x, (a, 1), (a, 2))
            self.finish(a, 3)
            self.finish(b, 3)
            for j in spare+[c]:
                self.finish(j, 4)
            return
        for _ in range(count-1):
            self.group(pool[0], pool[1:q], [])
            pool = pool[q:]
        self.group(pool[0], pool[1:q], pool[q:])

    def cross_group(self, a, pool, quota, send_from_other):
        # Match the first quota insertions with z instead of an arm.
        def insert():
            nonlocal quota
            if quota:
                self.jump(self.z, self.x, (a, 1))
                send_from_other()
                quota -= 1
            else:
                donor = pool.pop()
                self.transfer(donor, a)
                self.finish(donor, 3)

        def supply():
            donor = pool.pop()
            self.send(donor)
            self.finish(donor, 4)

        def fill(j):
            if j == 1:
                supply()
                insert()
            elif j == 2:
                supply()
                self.jump(self.x, (a, 1), (a, 2))
                fill(1)
            else:
                self.outward(a, j)
                fill(j-2)
                fill(j-1)

        self.send(a)
        insert()
        for i in range(4, self.size[a], 2):
            for j in range(2, i-2, 2):
                fill(j)
            self.inward(a, i)
            for j in range(i-1, 1, -2):
                self.outward(a, j)
            fill(1)
        assert not quota and not pool


def witness(n, sx, sy):
    q = 1+fib(n-1)
    target, d = predict(n, sx, sy)
    a, b = sorted((sx, sy), key=lambda t: (t-1) % q, reverse=True)
    board = Board(n, a, b)
    x, y = Local(board, 0), Local(board, a)
    for j in range(n, 1, -2):
        x.outward(0, j)
    board.jump(board.z, x.x, (0, 1))
    board.jump((a, 1), y.x, board.z)
    y.finish(a, 3)
    left, right = list(range(1, a)), list(range(a+1, a+b))
    if not d:
        x.finish_set(left, q)
        y.finish_set(right, q)
    else:
        assert 3*d <= q and d <= 1+fib(n-3)
        ix, iy = (a-1)//q*q, (b-1)//q*q
        for i in range(0, ix, q):
            x.group(left[i], left[i+1:i+q], [])
        for i in range(0, iy, q):
            y.group(right[i], right[i+1:i+q], [])
        extra = right[iy+2*d:]
        right = right[iy:iy+2*d]

        def send():
            u, v = right.pop(), right.pop()
            donor = v
            for j in extra:
                y.send(j)
                y.transfer(donor, j)
                donor = j
            y.send(u)
            board.jump((donor, 1), y.x, board.z)
            y.finish(v, 3)
            y.finish(u, 4)
            for j in extra:
                y.finish(j, 4)
            extra.clear()

        x.cross_group(left[ix], left[ix+1:], d, send)
        assert not right and not extra
    return board.check(target)


def verify():
    runs = states = 0
    for sx in range(3, 7):
        for sy in range(sx, 7):
            if sx+sy > 10:
                continue
            got, count = solve(3, sx, sy)
            assert got == predict(3, sx, sy)[0]
            runs += 1
            states += count
    print("direct", runs, states)
    sizes = Counter()
    runs = moves = 0

    def test(n, a, b):
        nonlocal runs, moves
        score, d = predict(n, a, b)
        q = 1+fib(n-1)
        m = (a-1)//q
        best = 0
        # For each candidate on the first side compute the maximal other count.
        for tx in range(m+2):
            u = a-q*tx
            v = max(3-2*u, (4-u)//2)
            best = max(best, tx+(b-v)//q)
        assert score == n//2*(a+b)+2+best
        moves += witness(n, a, b)
        sizes[n] += bool(d)
        runs += 1

    for n in (3, 5, 7, 9, 11):
        q = 1+fib(n-1)
        for r, s in product(range(q), repeat=2):
            a, b = 1+r, 1+s
            if a < 4:
                a += q if q > 2 else 4
            if b < 4:
                b += q if q > 2 else 4
            test(n, a, b)
            test(n, a+q, b+q)
    for n in range(13, 22, 2):
        q = 1+fib(n-1)
        for d in (1, q//3):
            for eps in (-1, 0, 1):
                test(n, q+1-d, q+1+2*d+eps)
    print("constructed", runs, moves, sorted(sizes.items()))
    for k in range(2, 513):
        a, b, r = 0, 1, 0
        while True:
            a, b, r = b, (a+b) % k, r+1
            if not r % 2 and r >= 4 and a == k-1:
                break
        assert (1+fib(r)) % k == 0
    print("all periods 2..512")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    verify()
