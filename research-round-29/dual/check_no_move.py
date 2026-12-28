"""Construct legal plays on rooted combs and check small boards by shortest paths."""
from collections import deque
from itertools import combinations_with_replacement
from random import Random

X, Q = 0, 1


class Board:
    def __init__(self, leaves):
        self.edges = [(X, Q)]
        self.arms = []
        n = 2
        for branch in sorted(leaves, key=len):
            j = len(branch)
            assert j >= 1 and min(branch) >= 1
            m = list(range(n, n + 2*j + 2, 2))
            c = [Q] + [a + 1 for a in m]
            self.edges.extend((c[i], a) for i, a in enumerate(m))
            self.edges.extend((a, c[i+1]) for i, a in enumerate(m))
            n += 2*j + 2
            leaf = [None]
            for i, count in enumerate(branch, start=1):
                leaf.append(n)
                self.edges.extend((c[i], n + t) for t in range(count))
                n += count
            self.arms.append((m, c, leaf))
        self.n = n
        self.sizes = [len(m)-1 for m, _, _ in self.arms]
        self.tau = 1 + sum(j+1 for j in self.sizes)
        self.adj = set(self.edges) | {(v, u) for u, v in self.edges}

    def formula(self, quota):
        n = len(self.arms)-1
        return min((self.tau + sum(self.sizes[:b]) + max(0, n-3*b), b)
                   for b in range(n+1) if n <= 4*b+2*quota)

    def replay(self, quota, word=None):
        opt, b = self.formula(quota)
        occ = set(range(self.n))
        used = []
        jumps = 0

        def root(letter):
            used.append(letter)
            if letter == 'C':
                assert X not in occ
                occ.add(X)
            else:
                occ.remove(X)
                if letter == 'U':
                    occ.remove(Q)
                elif letter == 'L':
                    assert Q not in occ
                    occ.add(Q)
                else:
                    assert letter == 'D'

        def jump(a, z, t):
            nonlocal jumps
            assert (a, z) in self.adj and (z, t) in self.adj
            assert t not in occ
            occ.remove(a)
            occ.remove(z)
            occ.add(t)
            jumps += 1

        def sweep(i):
            m, c, _ = self.arms[i]
            for k in range(1, len(m)):
                jump(m[k], c[k], m[k-1])

        def take(i):
            m, c, _ = self.arms[i]
            jump(c[1], m[0], Q)

        def send(i, target):
            jump(self.arms[i][0][0], Q, target)
            sweep(i)

        def put(i):
            m, c, _ = self.arms[i]
            jump(Q, m[0], c[1])
            sweep(i)

        def group(i, rest, refill=False):
            assert 0 <= len(rest) <= 3
            m, c, leaf = self.arms[i]
            if len(rest) == 3:
                temp = rest[1]
                take(temp)
                send(rest[2], self.arms[temp][0][0])
            take(i)
            if rest:
                send(rest[0], m[0])
            if refill:
                jump(X, Q, m[0])
            first = 1
            if len(rest) >= 2:
                first = 2
                jump(c[2], m[1], c[1])
                take(i)
                if len(rest) == 2:
                    send(rest[1], m[0])
                else:
                    put(temp)
            for k in range(first, len(m)):
                jump(c[k+1], m[k], c[k])
            for k in range(first, len(m)):
                jump(leaf[k], c[k], m[k])

        def lift():
            if X not in occ:
                root('C')
            root('L')

        def pair(i, h):
            take(i)
            send(h, self.arms[i][0][0])
            lift()
            put(i)

        n = len(self.arms)-1
        if word is not None:
            assert n == 1
            root(word[0])
            if word == 'DL':
                send(1, X)
                lift()
                send(0, X)
            elif word == 'D':
                send(1, X)
                group(0, [], refill=True)
            elif word == 'UCL':
                pair(0, 1)
            else:
                assert word in ('U', 'UC')
                if word == 'UC':
                    root('C')
                group(0, [1])
        elif n == b == 1:
            root('U')
            group(0, [1])
        else:
            root('D')
            send(n, X)
            rest = list(range(b, n))
            for i in range(b):
                size = 3 + (i < n-3*b) - (i < 3*b-n)
                group(i, [rest.pop() for _ in range(size-1)])
            while len(rest) >= 2:
                pair(rest.pop(), rest.pop())
            if rest:
                lift()
                send(rest.pop(), X)

        assert not any(a in occ and z in occ for a, z in self.edges)
        C, D, U, L = (used.count(i) for i in 'CDUL')
        loss = self.n - len(occ)
        assert loss == jumps + D + 2*U - C
        if word is None:
            assert jumps + D + U + L == opt and L <= quota
            assert L == (max(0, n-4*b)+1)//2
            if not quota:
                assert not C
        else:
            assert ''.join(used) == word
            return loss-self.tau, C-D, C+D+2*L-2*U

    def two(self):
        j = self.sizes[0]
        rows = {'DL': (0, -1, 3), 'D': (j+1, -1, 1), 'UCL': (1, 1, 1),
                'U': (j+1, 0, -2), 'UC': (j, 1, -1)}
        for word, row in rows.items():
            assert self.replay(1, word) == row
        # Prices and deficits in units of 1/scale.
        if j <= 2:
            eta, theta, deficit, mix = 4-j, j+2, 4*j+2, ['DL', 'U', 'UC']
        else:
            eta, theta, deficit, mix = 2*j-3, 2*j+1, 4*j+6, ['DL', 'U', 'U', 'UCL']
        scale = 6 if j <= 2 else 8
        for e, t, z, k, words in [(eta, theta, deficit, scale, mix),
                                  (3, 1, 4*j+2, 4, ['D', 'UC'])]:
            for h in words:
                a, p, q = rows[h]
                assert a*k + p*e + q*t == z
            assert all(sum(rows[h][i] for h in words) == 0 for i in [1, 2])
        return eta, theta, scale, deficit

    def direct(self, lift, eta, theta, scale):
        """All O,C,D,U and optionally L.  Integer edge lengths eta*A+theta*B."""
        n = self.n
        assert n <= 20
        moves = [(1, 0, 2*theta), (0, 1, 0), (3, 0, 2*eta)]
        if lift:
            moves.append((1, 2, 2*theta))
        for a, z in self.adj:
            for c in range(n):
                if c != a and (z, c) in self.adj:
                    moves.append(((1 << a) | (1 << z), 1 << c, eta+theta))
        inf = 10**9
        best = inf
        edges = [(1 << a) | (1 << b) for a, b in self.edges]
        full = (1 << n)-1
        dist = {full: 0}
        queue = deque([(full, 0)])
        while queue:
            s, value = queue.popleft()
            if value != dist[s]:
                continue
            if all(s & ab != ab for ab in edges):
                best = min(best, value+(scale-eta-theta)*(n-s.bit_count()))
            for start, end, weight in moves:
                if s & (start | end) == start:
                    z = s ^ start ^ end
                    if value + weight < dist.get(z, inf):
                        dist[z] = value + weight
                        queue.append((z, value + weight))
        return best, len(dist)


def main():
    rng = Random(2901)
    count = maximum = 0
    for p in range(1, 51):
        for _ in range(3):
            board = Board([[rng.randint(1, 4) for _ in range(rng.randint(1, 10))]
                           for _ in range(p)])
            maximum = max(maximum, board.n)
            for quota in range(1+p//2):
                board.replay(quota)
                count += 1
    for j in range(1, 101):
        Board([[1]*j, [2]*(j+1)]).two()
    print('replay', count, maximum, 'two', 100)
    for p in range(1, 4):
        count = reach = run = 0
        for teeth in combinations_with_replacement([(1,), (2,), (1, 1), (1, 2),
                                                     (2, 1), (1, 1, 1), (1,)*4], p):
            board = Board(teeth)
            if board.n > 18:
                continue
            count += 1
            for lift in (0, 1):
                best, states = board.direct(lift, 1, 1, 2)
                assert best == 2*board.formula(lift)[0]
                reach += states
                run += 1
                if p == 2:
                    eta, theta, scale, deficit = board.two()
                    if not lift:
                        eta, theta, scale, deficit = 3, 1, 4, 4*board.sizes[0]+2
                    best, _ = board.direct(lift, eta, theta, scale)
                    assert best == scale*board.tau + deficit
                    run += 1
        print('direct', p, count, reach, run)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    main()
