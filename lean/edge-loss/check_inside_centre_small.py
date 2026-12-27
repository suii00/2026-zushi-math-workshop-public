"""Independent graph checks for InsideCentre.md."""
from functools import cache
from itertools import combinations


def bits(m):
    while m:
        i = m & -m
        yield i
        m -= i


class Board:
    def __init__(self, t):
        self.t = t
        self.adj = {}
        self.h, self.y = self.pair()
        self.arms = [self.pair() for _ in range(t-1)]
        for x, _ in self.arms:
            self.edge(self.h, x)
        self.d = (1 << (2*t))-1

    def point(self):
        v = 1 << len(self.adj)
        self.adj[v] = 0
        return v

    def edge(self, a, b):
        assert a != b
        self.adj[a] |= b
        self.adj[b] |= a

    def pair(self):
        a, b = self.point(), self.point()
        self.edge(a, b)
        return a, b

    def clique(self, nodes):
        for a, b in combinations(nodes, 2):
            self.edge(a, b)

    def verify(self, all_centres=False):
        adj = self.adj
        n = len(adj)
        full = (1 << n)-1

        @cache
        def numbers(m):
            if not m:
                return 0, 0
            a = m & -m
            alpha, nu = numbers(m-a)
            alpha = max(alpha, 1+numbers((m-a) & ~adj[a])[0])
            for b in bits(m & adj[a]):
                nu = max(nu, 1+numbers(m-a-b)[1])
            return alpha, nu

        alpha, nu = numbers(full)
        assert n-alpha-nu == self.t
        assert numbers(full-self.d) == (alpha, n-2*self.t-alpha)

        @cache
        def match(d, v):
            # A perfect matching on d, with every edge meeting N[v].
            if not d:
                return True
            a = d & -d
            return any((a | b) & (v | adj[v]) and match(d-a-b, v)
                       for b in bits(d & adj[a]))

        assert match(self.d, self.h)
        if all_centres:
            valid = outside = inside = 0
            for d in range(1, full+1):
                k = d.bit_count()
                if k % 2 or k < 2*self.t or n-k < alpha:
                    continue
                if numbers(d)[1] != k//2 or numbers(full-d) != (alpha, n-k-alpha):
                    continue
                valid += 1
                for v in adj:
                    if match(d, v):
                        if d & v:
                            inside += 1
                        else:
                            outside += 1
                        assert v == self.h
            assert outside == 0 and inside > 0
            print('all endpoint sets', valid, 'inside', inside, 'outside', outside)

        jumps = sorted({(a+b, c) for a in adj for b in bits(adj[a])
                        for c in bits(adj[b]-a)})

        @cache
        def reaches(m):
            if m.bit_count() == alpha:
                return not any(adj[i] & m for i in bits(m))
            return any(reaches(m-p+c) for p, c in jumps if m & (p+c) == p)

        assert any(reaches(full-a) for a in adj)
        return n, alpha, nu, alpha


def required(t):
    b = Board(t)
    independent = [b.point() for _ in range(3)]
    covered = [b.point() for _ in range(3)]
    b.clique(covered)
    for a in independent:
        for c in [b.h, b.y, *covered]:
            b.edge(a, c)
    for arm in b.arms:
        b.clique((*arm, *b.pair()))
    return b


def common(t, separate, exposed):
    b = Board(t)
    roots = [b.y]+[x for x, _ in b.arms]
    target = (b.point(),) if exposed else b.pair()
    b.clique((*roots, *target))
    if separate:
        b.clique((b.h, *b.pair()))
    else:
        for a in target:
            b.edge(b.h, a)
    for _, y in b.arms:
        b.clique((y, *b.pair()))
    return b


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    print('required', required(3).verify(True), flush=True)
    different = required(4)
    x, z, w = (a[0] for a in different.arms)
    different.edge(x, z)
    different.edge(w, different.y)
    print('with edges', different.verify(), flush=True)
    for args in ((4, False, True), (4, False, False), (4, True, False), (5, True, False)):
        print(args, common(*args).verify(), flush=True)
