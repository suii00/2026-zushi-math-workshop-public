"""Replay one fixed board at several budgets, checking each jump and charge."""
from itertools import product

from check_spectrum import distances, nonnegative, weight


class Board:
    def __init__(self):
        self.adj = []
        self.jumps = self.paid = 0

    def edge(self, a, b):
        self.adj[a].add(b)
        self.adj[b].add(a)

    def add(self, parent=None):
        v = len(self.adj)
        self.adj.append(set())
        if parent is not None:
            self.edge(parent, v)
        return v

    def square(self, parent=None, full=True):
        v = self.add(parent)
        u = self.add(v)
        self.add(u)
        self.add(u)
        self.add(v+3)
        if full:
            self.edge(v+2, v+4)
        return v

    def reset(self):
        self.live = set(range(len(self.adj)))
        self.dist, self.parent = distances(self.adj, 0)
        self.paid = self.jumps = 0

    def jump(self, a, b, c):
        assert b in self.adj[a] and c in self.adj[b] and c not in self.live
        self.live.remove(a)
        self.live.remove(b)
        self.live.add(c)
        self.paid += 1
        self.jumps += 1

    def set(self, x, fill=False):
        assert fill != (x in self.live)
        if x == 0:
            if fill:
                self.live.add(x)
            else:
                self.live.remove(x)
                self.paid += 1
        elif self.parent[x] == 0:
            self.live.remove(0)
            if fill:
                self.live.add(x)
            else:
                self.live.remove(x)
            self.paid += 1
            self.set(0, True)
        else:
            y = self.parent[x]
            z = self.parent[y]
            if fill:
                self.jump(z, y, x)
                self.set(z, True)
            else:
                self.set(z)
                self.jump(x, y, z)
            self.set(y, True)

    def finish(self):
        assert all(not self.live.intersection(self.adj[x]) for x in self.live)
        return len(self.live)


def tour(length, t, cutoff):
    b = Board()
    for i in range(length+1):
        b.add(i-1 if i else None)
    forks = {}
    for v in (4, 8, 12):
        z = b.add(v)
        for j in range(2*t):
            b.add(z+j)
        w = z+2*t
        forks[v] = z, b.square(w), b.square(w)
    b.reset()
    for v in forks:
        if v < cutoff:
            for a in forks[v][1:]:
                b.set(a+4)
                b.set(a+1)
    b.set(0)
    for v in range(0, length-1, 2):
        b.jump(v+2, v+1, v)
        if v in forks:
            z, a, c = forks[v]
            b.jump(z, v, v-1)
            b.jump(v-2, v-1, v)
            b.jump(z+2, z+1, z)
            b.jump(z, v, v-1)
            for j in range(2, 2*t, 2):
                b.jump(z+j+2, z+j+1, z+j)
            if v >= cutoff:
                w = z+2*t
                b.jump(a+1, a, w)
                b.jump(c, w, a)
                b.jump(a+4, a+3, a+1)
                b.jump(a, a+1, a+3)
                b.jump(c+3, c+1, c)
                b.jump(c+2, c+4, c+3)
    tail = sum(v >= cutoff for v in forks)
    # Spine has length//2 + (length % 2) pegs minus one per fork.
    assert b.finish() == (length+1)//2 + len(forks)*(t-2+6) - 2*tail
    return b.jumps


def mixed(parts):
    # Ordinary pair 0, fork -1 with a preparatory pair, triangle runs 1..4.
    b = Board()
    p = b.add()
    word = []
    count = 0
    for t in parts:
        if t <= 0:
            u = b.add(p)
            v = b.add(u)
            word.append((v, u, p))
            count += 1
            if not t:
                p = v
                continue
            j = b.add(v)
            k = b.add(j)
            x = b.add(v)
            y = b.add(x)
            z = b.add(y)
            word.extend([(k, j, v), (x, v, u), (p, u, v),
                         (z, y, x), (x, v, u)])
            p = k
            continue
        for i in range(t):
            q = b.add(p)
            b.add(q)
            a = b.add(q)
            d = b.add(a)
            c = b.add(a)
            b.edge(d, c)
            word.append((a, q, p))
            if i:
                word.append((p, prev_a, prev_c))
            word.append((d, c, a))
            p, prev_a, prev_c = d, a, c
        u = b.add(p)
        v = b.add(u)
        word.extend([(v, u, p), (p, prev_a, prev_c)])
        p = v
        count += 2*t+1
    b.reset()
    b.set(0)
    for step in word:
        b.jump(*step)
    assert b.finish() == count and p not in b.live
    return b.jumps


def shapes(k):
    if not k:
        yield ()
        return
    for j in range(k):
        yield from product([False, True], shapes(j), shapes(k-j-1))


def recursive(shape):
    b = Board()
    depths, children, parent = {}, {}, {}

    def expand(s, up, depth):
        v = b.square(up, not s or s[0])
        depths[v], parent[v] = depth, up
        children[v] = [expand(x, v+4, depth+1) for x in s[1:]]
        return v

    expand(shape, None, 0)
    height = max(depths.values())

    def play(v, uc):
        assert (v in b.live) == uc
        if uc:
            b.jump(v+4, v+3, v+1)
            if children[v]:
                x, y = children[v]
                b.jump(x+1, x, v+4)
                b.jump(y, v+4, x)
                play(x, True)
                play(y, False)
            b.jump(v, v+1, v+3)
        else:
            b.jump(v+3, v+1, v)
            if children[v]:
                x, y = children[v]
                b.jump(x, v+4, v+3)
                b.jump(y+1, y, v+4)
                b.jump(v+3, v+4, y)
                play(x, False)
                play(y, True)
            else:
                b.jump(v+2, v+4, v+3)

    jumps = 0
    for k in range(height+2):
        b.reset()
        for v, d in depths.items():
            assert b.dist[v] == 4*d
            if d == k:
                b.set(v)
                play(v, False)
        for v, d in reversed(list(depths.items())):
            if d < k:
                b.set(v+4)
                b.set(v+1)
        tail = sum(d >= k for d in depths.values())
        assert b.finish() == 3*len(depths)-tail
        f = [0, 1]
        while len(f) <= 4*k+2:
            f.append(f[-1]+f[-2])
        assert b.paid <= 2*len(b.adj)*f[4*k+2]
        jumps += b.jumps

    # At a cut a whole subtree attaches by a single edge.
    # Verify the lower bound on the occupation change across every such edge.
    checked = 0
    for v in parent:
        if v == 0:
            continue
        w = parent[v]
        dist, _ = distances(b.adj, w)
        assert dist[0] == 4*depths[v]-1
        down, _ = distances(b.adj, v)
        inside = {x for x in dist if down[x] == dist[x]-1}
        assert all(y in inside or (x, y) == (v, w)
                   for x in inside for y in b.adj[x])
        u = {x: (0, 0) if x in inside else weight(dist[x]) for x in dist}
        for x in dist:
            for y in b.adj[x]:
                for z in b.adj[y]-{x}:
                    charge = 0
                    if y == w:
                        charge = int(z == v)
                    if y == v:
                        charge = int(x == w)-int(z == w)
                    assert nonnegative(*(u[x][i]+u[y][i]-u[z][i]-(charge if i == 0 else 0)
                                         for i in (0, 1)))
                    checked += 1
    return height+2, jumps, checked


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    tours = [tour(*args) for args in product(range(14, 18), range(1, 4), (4, 8, 12, 16))]
    print('fork tours', len(tours), 'jumps', sum(tours))
    runs = [mixed(parts) for parts in product(range(-1, 5), repeat=4)]
    print('mixed runs', len(runs), 'jumps', sum(runs))
    data = [recursive(s) for k in range(4) for s in shapes(k)]
    plays, jumps, checked = map(sum, zip(*data))
    print('boards', len(data), 'cuts', plays, 'jumps', jumps, 'weighted triples', checked)
