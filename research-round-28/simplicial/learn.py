"""Recover the recurrent part of a Hamming nonexpansive map from a periodic point.

Python 3.12, only the oracle is given access to the map. Coordinate i is the
bit of weight 2**i. Literal 2*i+a means the value of bit i is a.
"""
from collections import defaultdict
from observation import Candidate


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def lit(x, i):
    return 2*i+((x >> i) & 1)


class Map:
    def __init__(self, perm, x, fx):
        self.p = tuple(perm)
        self.n = len(perm)
        self.inv = tuple(self.p.index(j) for j in range(self.n))
        self.sign = 0
        self.sign = self(x) ^ fx

    def __call__(self, x):
        return self.sign ^ sum(1 << self.p[i] for i in bits(x))

    def pre(self, v):
        return 2*self.inv[v//2]+((v ^ (self.sign >> (v//2))) & 1)


class Hull:
    def __init__(self, n):
        self.n = n
        self.indices = range(n)
        self.rel = [0]*(2*n)

    def literals(self, x):
        return sum(1 << lit(x, i) for i in self.indices)

    def contains(self, x):
        z = self.literals(x)
        return all(z & ~self.rel[v] == 0 for v in bits(z))

    def pick(self, required):
        # Every pairwise compatible partial assignment extends by majority.
        available = (1 << (2*self.n))-1
        for v in bits(required):
            available &= self.rel[v]
        if required & ~available:
            return None
        x = 0
        for i in self.indices:
            v = 2*i+int(not (available >> (2*i) & 1))
            assert available >> v & 1
            x |= (v & 1) << i
            available &= self.rel[v]
        return x

    def active(self, i):
        return bool(self.rel[2*i] and self.rel[2*i+1])

    def block(self, i):
        return {j for j in self.indices if self.rel[2*i] in
                (self.rel[2*j], self.rel[2*j+1])}

    def boundary(self, i):
        # x_i=0, and the entire tied block can be flipped at once.
        linked = self.block(i)
        outside = sum(3 << (2*j) for j in self.indices if j not in linked)
        req = 1 << (2*i)
        for v in bits(outside & ~self.rel[2*i+1]):
            req |= 1 << (v ^ 1)
        x = self.pick(req)
        assert x is not None and self.contains(x ^ sum(1 << j for j in linked))
        return x

    def add_orbit(self, x, sigma):
        assert not self.contains(x)
        z = x
        for _ in range(4*self.n**2):
            w = self.literals(z)
            for v in bits(w):
                self.rel[v] |= w
            z = sigma(z)
            if z == x:
                break

    def refine(self, sigma, edges, x):
        # Prescribed edges come from an actual periodic orbit.
        p = [-1]*self.n
        for i, j in edges:
            assert p[i] in (-1, j)
            p[i] = j
        for i in self.indices:
            if p[i] == -1:
                p[i] = next(sigma.p[k] for k in sorted(self.block(i))
                            if sigma.p[k] not in p)
        return Map(p, x, sigma(x))

    def split(self, sigma, query):
        for i in self.indices:
            if self.active(i) and len(self.block(i)) > 1:
                break
        else:
            return None
        x, seen, path = self.boundary(i), {}, []
        while lit(x, i) not in seen:
            seen[lit(x, i)] = len(path)
            fx = sigma(x)
            diff = fx ^ query(x ^ (1 << i))
            assert diff.bit_count() == 1
            j = diff.bit_length()-1
            assert sigma.inv[j] in self.block(i)
            path.append((i, j))
            x, i = fx, j
        loop = path[seen[lit(x, i)]:]
        new = self.refine(sigma, loop, x)
        self.add_orbit(x ^ (1 << i), new)
        assert len(self.block(i)) == 1
        return new


def loops(arrows):
    seen = set()
    for start in sorted(arrows):
        path, where = [], {}
        u = start
        while u in arrows and u not in seen:
            seen.add(u)
            where[u] = len(path)
            path.append(u)
            u = arrows[u]
        if u in where:
            yield path[where[u]:]


class Learn(Hull):
    def __init__(self, n, func, seed):
        super().__init__(n)
        self.counts = [0]*3
        self.evidence = defaultdict(list)
        cache = {}

        def query(x):
            if x not in cache:
                cache[x] = func(x)
                self.counts[self.stage] += 1
            return cache[x]
        self.query = query
        self.stage = 0
        trace = [seed]
        for _ in self.indices:
            trace.append(query(trace[-1]))
        s = Candidate(n, trace)
        self.sigma = Map([s.take.index(i) for i in self.indices], seed, trace[1])
        self.add_orbit(seed, self.sigma)
        self.stage = 1
        while (s := self.split(self.sigma, query)) is not None:
            self.sigma = s
        self.stage = 2
        while self.grow():
            pass
        assert self.counts[1] <= 2*n*n and self.counts[2] <= 4*n*n

    def domain(self, u, complete):
        # For a dormant direction stop at the first positive response
        # until its arrow belongs to a cycle.
        i = u//2
        samples = self.evidence[u]
        s = self.sigma
        while True:
            required = 1 << u
            yes = 0
            arrow = None
            for x, j in samples:
                if j < 0:
                    return None, None
                ok = j == s.p[i] if self.active(i) else not self.active(j)
                if ok:
                    v = lit(s(x), j)
                    assert arrow in (None, v)
                    arrow = v
                    yes |= self.literals(x)
                else:
                    required |= 1 << (lit(x, s.inv[j]) ^ 1)
            if arrow is None:
                x = self.pick(required)
                if x is None:
                    return None, None
            elif not complete:
                return arrow, None
            else:
                for v in bits(((1 << (2*self.n))-1) & ~yes):
                    x = self.pick(required | (1 << v))
                    if x is not None:
                        break
                else:
                    return arrow, required
            diff = s(x) ^ self.query(x ^ (1 << i))
            assert diff.bit_count() <= 1
            samples.append((x, diff.bit_length()-1))

    def grow(self):
        arrows = {}
        for u in range(2*self.n):
            if self.rel[u]:
                v, _ = self.domain(u, False)
                if v is not None:
                    arrows[u] = v
        for loop in loops(arrows):
            boxes = {}
            for u in loop:
                v, boxes[u] = self.domain(u, True)
                assert v == arrows[u]
            # Greatest invariant set in the product of the boxes.
            changed = True
            while changed:
                changed = False
                for u in loop:
                    old = boxes[u]
                    for w in bits(boxes[arrows[u]]):
                        boxes[u] |= 1 << self.sigma.pre(w)
                    changed |= old != boxes[u]
            for u in loop:
                i = u//2
                # A single missing pair of the flipped image is enough.
                missing = ((1 << (2*self.n))-1) & ~self.rel[u ^ 1]
                for v in bits(missing):
                    if v//2 == i and v != (u ^ 1):
                        continue
                    req = boxes[u] | (1 << (u if v//2 == i else v))
                    x = self.pick(req)
                    if x is not None:
                        assert not self.contains(x ^ (1 << i))
                        edges = [(a//2, arrows[a]//2) for a in loop]
                        self.sigma = self.refine(self.sigma, edges, x)
                        self.add_orbit(x ^ (1 << i), self.sigma)
                        return True
        return False
