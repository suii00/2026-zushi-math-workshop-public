"""Exact observation tests for Hamming non-expansive maps. Python 3.12."""

from itertools import combinations_with_replacement, product
from math import gcd, lcm
from random import Random

from perturb import direct, maps
from profiles import random_circuit, turn


def forward(n):
    return max(2*n, (n+1)**2//4 - (0, 0, 2, 1)[n % 4])


def arbitrary(n):
    assert n >= 11
    return n*n//4 - (1, 0, 4, 0)[n % 4]


class Candidate:
    """A signed permutation fitted to the first n evaluations."""

    def __init__(self, n, trace):
        self.n = n
        cols = [sum(((x >> i) & 1) << t for t, x in enumerate(trace)) for i in range(n)]
        mask = (1 << n)-1
        used = set()
        self.take = []
        self.neg = 0
        for j, y in enumerate(cols):
            for i, x in enumerate(cols):
                d = ((y >> 1) ^ x) & mask
                if i not in used and d in (0, mask):
                    used.add(i)
                    self.take.append(i)
                    self.neg |= int(bool(d)) << j
                    break
            else:
                raise ValueError("no matching of signed columns")
        self.pos, self.negative, self.cycles = [], [], []
        seen = set()
        for j in range(n):
            if j in seen:
                continue
            cycle, i, sign = [], j, 0
            while i not in seen:
                cycle.append(i)
                seen.add(i)
                sign ^= (self.neg >> i) & 1
                i = self.take[i]
            assert i == j
            (self.negative if sign else self.pos).extend(cycle)
            self.cycles.append((j, len(cycle)))

    def __call__(self, x):
        return self.neg ^ sum(((x >> i) & 1) << j for j, i in enumerate(self.take))

    def period(self, trace):
        p = 1
        for j, k in self.cycles:
            u = [(x >> j) & 1 for x in trace[:2*k]]
            t = next(h for h in range(1, 2*k+1)
                     if 2*k % h == 0 and u[h:]+u[:h] == u)
            p = lcm(p, t)
        return p


def pairs(states, n):
    """Support of all one- and two-coordinate projections, as bit masks."""
    rows = [[0]*n for _ in range(n)]
    for x in states:
        for i in range(n):
            a = 2*((x >> i) & 1)
            for j in range(n):
                rows[i][j] |= 1 << (a+((x >> j) & 1))
    return rows


def completion(assign, support):
    """Extend an assignment all of whose binary projections are supported."""
    for i in range(len(support)):
        if i not in assign:
            for bit in (0, 1):
                if all(support[i][j] >> (2*bit+u) & 1 for j, u in assign.items()):
                    assign[i] = bit
                    break
            else:
                raise AssertionError("incompatible partial assignment")
    return sum(b << i for i, b in assign.items())


def test(f, x, n, adaptive=True):
    """Least period, zero for transient. Count calls even for repeated inputs."""
    trace = [x]
    for _ in range(n):
        trace.append(f(trace[-1]))
    try:
        sigma = Candidate(n, trace)
    except ValueError:
        return 0, n
    displacement = (trace[1] ^ x).bit_count()
    p, q = len(sigma.pos), len(sigma.negative)
    extra = False
    if not adaptive:
        depth = forward(n)
    elif displacement <= 3 and n not in (11, 12):
        depth, extra = 2*n, True
    elif n < 11:
        depth = forward(n)
    elif q <= 2:
        depth = arbitrary(n)
    else:
        depth, extra = max(2*n, p*p//4), True
    for t in range(n, depth):
        y = f(trace[-1])
        if sigma(trace[-1]) != y:
            return 0, t+1
        trace.append(y)
    count = depth
    if extra:
        full_trace = trace[:]
        # The following states are simulated with sigma. Do not query f.
        while len(full_trace) < forward(n):
            full_trace.append(sigma(full_trace[-1]))
        all_pairs = pairs(full_trace, n)
        seen = pairs(trace[:-1], n)
        for i in sigma.pos:
            partial = {}
            for j in sigma.negative:
                missing = all_pairs[i][j] & ~seen[i][j]
                for b in range(4):
                    if missing >> b & 1:
                        a, c = divmod(b, 2)
                        assert partial.get(i, a) == a
                        partial[i], partial[j] = a, c
            if partial:
                z = completion(partial, all_pairs)
                count += 1
                if f(z) != sigma(z):
                    return 0, count
                trace.append(z)
        assert pairs(trace[:depth]+trace[depth+1:], n) == all_pairs
    return sigma.period(trace), count

def bounded(f, x, n, truth):
    for adaptive in (False, True):
        out, used = test(f, x, n, adaptive)
        assert out == truth, (x, n, out, truth)
        if adaptive and (x ^ f(x)).bit_count() <= 3:
            assert used <= 3*n
        if adaptive and n >= 11:
            assert used <= arbitrary(n)
        elif not adaptive or (x ^ f(x)).bit_count() > 3:
            assert used <= forward(n)
    return used


def reset_gate(x, gate):
    return x ^ gate if x & gate == gate else x


def rotation(x, a, b, z):
    return turn(x & ((1 << a)-1), a, 0) | (turn(x >> a, b, z) << a)


def forward_lower(n):
    length = forward(n)
    if length == 2*n:
        if n == 1:
            x, gate = 0, 1
        else:
            x, gate = (1 << n)-2, 1 | (1 << (n-1))

        def step(y):
            return turn(y, n, 1)
    else:
        a, b = next((u, n-u) for u in range(1, n) if gcd(u, 2*(n-u)) == 1
                    and u*(n-u+1) == length)
        # The upper bits in reverse order give the first b observed bits.
        neg = 0
        for k in range(b):
            t = a-1+a*k
            neg |= ((t//b) & 1) << (b-1-(t % b))
        x, gate = 1 | (neg << a), (1 << (a-1)) | (1 << (n-1))

        def step(y):
            return rotation(y, a, b, 1)

    def altered(y):
        return step(reset_gate(y, gate))

    s = x
    for _ in range(length-1):
        assert step(s) == altered(s)
        s = step(s)
    assert step(s) != altered(s)
    assert direct(altered, x) == 0
    p = direct(step, x)
    assert p > 0
    return max(bounded(step, x, n, p), bounded(altered, x, n, 0))


def oracle_lower(n):
    a, b = next((u, n-u) for u in range(1, n) if u*(n-u) == arbitrary(n)
                and gcd(u, n-u) == 1)
    start = 1 | (1 << a)
    mask = (1 << a)-1

    def clip(s):
        return s if s.bit_count() == 1 else 0

    def base(s):
        return rotation(clip(s & mask) | (clip(s >> a) << a), a, b, 0)
    # There are ab possible hidden gates. A query exposes at most one.
    assert bounded(base, start, n, a*b) == a*b
    for i in range(a):
        for j in range(b):
            gate = (1 << i) | (1 << (a+j))
            # Apply the gate after rotation, which merely permutes the tests.
            def altered(s):
                return reset_gate(base(s), gate)
            assert direct(altered, start) == 0
    return a*b


def max_word(a, b, sign1, sign2):
    """Longest possible time to first 11, including that position."""
    def traces(k, sign):
        for z in product((0, 1), repeat=k):
            yield z + tuple(1-c for c in z) if sign else z

    best = 0
    for x in traces(a, sign1):
        for y in traces(b, sign2):
            length = lcm(len(x), len(y))
            # Scan two full periods to include the cyclic wraparound.
            if not any(x[t % len(x)] and y[t % len(y)] for t in range(length)):
                continue
            gap = 0
            for t in range(2*length):
                gap += 1
                if x[t % len(x)] and y[t % len(y)]:
                    best = max(gap, best)
                    gap = 0
    return best


def verify():
    total = 0
    for n in range(1, 4):
        for f in maps(n):
            for x in range(1 << n):
                bounded(f.__getitem__, x, n, direct(f.__getitem__, x))
                total += 1
    print("cube", total)
    rng = Random(28)
    for n in range(4, 17):
        for _ in range(50):
            f = random_circuit(n, rng)
            x = rng.randrange(1 << n)
            bounded(f, x, n, direct(f, x))
    print("random circuits", 13*50)
    for n in range(1, 13):
        best = 2*n
        for a in range(1, n):
            b = n-a
            for i, j in combinations_with_replacement(range(2), 2):
                z = max_word(a, b, i, j)
                if (i, j) == (1, 1):
                    assert z <= 2*n
                best = max(best, z)
        assert best == forward(n)
    print("signed pairs up to 12")
    for n in range(1, 49):
        assert max([2*n]+[a*(b+1) for a in range(1, n) for b in range(1, n-a+1)
                          if gcd(a, 2*b) == 1]) == forward(n)
        used = forward_lower(n)
        if n >= 11:
            assert max(lcm(a, b) for a in range(1, n)
                       for b in range(1, n-a+1)) == arbitrary(n)
            optimum = oracle_lower(n)
            assert used <= optimum
            if n in (11, 12, 13, 14, 47, 48):
                print("n", n, "forward", forward(n), "arbitrary", optimum)
    print("lower bounds through 48")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    verify()
