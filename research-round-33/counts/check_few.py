"""Finite checks for Few.md, using exact arithmetic throughout."""
from fractions import Fraction
from itertools import product
from math import gcd
from random import Random


def euclid(u, v):
    first, second = "X", "Y"
    while u != v:
        if u > v:
            times = (u - 1) // v
            second = first * times + second
            u -= times * v
        else:
            times = (v - 1) // u
            first = first + second * times
            v -= times * u
    assert u == 1
    return first + second


def two(u, v, lo, hi, quota, period):
    nx, ny = quota
    prefix = min(nx, hi // v)
    word = "X" * prefix
    if prefix < nx and ny:
        x = prefix * v - (hi + 1 - u - v)
        pos = x * pow(v, -1, u + v) % (u + v)
        turn = period[pos:] + period[:pos]
        for letter in turn * (nx + ny):
            word += letter
            if word.count("X") == nx or word.count("Y") == ny:
                break
    word += "X" * (nx - word.count("X")) + "Y" * (ny - word.count("Y"))
    delta = 0
    for letter in word:
        delta += v if letter == "X" else -u
        if not lo <= delta <= hi:
            return False
    assert (word.count("X"), word.count("Y")) == quota
    return True


def check_two():
    periods = cases = 0
    for u, v in product(range(1, 33), repeat=2):
        if gcd(u, v) != 1:
            continue
        turn = euclid(u, v)
        assert turn == "".join("XY"[k*v//(u+v) - (k-1)*v//(u+v)]
                               for k in range(1, u + v + 1))
        periods += 1
        if max(u, v) > 6:
            continue
        for lo, hi in product(range(-6, 1), range(7)):
            reach = {(0, 0)}
            for x, y in product(range(5), repeat=2):
                if lo <= x*v-y*u <= hi and ((x-1, y) in reach or (x, y-1) in reach):
                    reach.add((x, y))
                assert two(u, v, lo, hi, (x, y), turn) == ((x, y) in reach)
                cases += 1
    print("two", periods, cases)


def paths(n, edges, z, root, k):
    """Enumerate simple paths without intermediate truncation, as in (1)."""
    result = list(z)
    spreads = []
    ratios = [Fraction(x, z[root]) for x in z]

    def visit(i, value, seen, shift):
        result[i] = min(result[i], value)
        spreads.append(k + shift - value / ratios[i])
        for u, j, b, a, s in edges:
            if u == i and j not in seen:
                visit(j, (value*b + s) // a, seen | {j}, shift + Fraction(s, a) / ratios[j])

    visit(root, k, {root}, Fraction(0))
    assert min(spreads) >= 0 and max(spreads) <= n
    return tuple(result)


def phase():
    """Compare the maximum-prefix formula with every feasible prefix vector."""
    rng = Random(401)
    tests = phases = repeated = 0
    for _ in range(90):
        n = rng.randrange(3, 6)
        z = tuple(2 * rng.randrange(1, 4) for _ in range(n))
        root = min(range(n), key=z.__getitem__)
        trace = [i for i, v in enumerate(z) for _ in range(v)]
        rng.shuffle(trace)
        edges = []
        for i in range(n):
            j = (i + 1) % n
            g = gcd(z[i], z[j])
            b, a = z[j] // g, z[i] // g
            net = [0]
            for v in trace:
                net.append(net[-1] + (v == i) * b - (v == j) * a)
            edges.extend([(i, j, b, a, -min(net)), (j, i, a, b, max(net))])

        def valid(x):
            return all(s + b*x[i] >= a*x[j] for i, j, b, a, s in edges)

        feasible = [[] for _ in range(z[root] + 1)]
        for x in product(*(range(v + 1) for v in z)):
            if valid(x):
                feasible[x[root]].append(x)
        for k, bucket in enumerate(feasible):
            bound = paths(n, edges, z, root, k)
            assert bound == tuple(map(max, zip(*bucket))) and valid(bound)
            tests += 1
        # Repeat this known balanced trace to visit recurrent phases.
        z = tuple(20 * c for c in z)
        cuts = [paths(n, edges, z, root, k) for k in range(z[root] + 1)]
        patterns = {}
        for k, (start, end) in enumerate(zip(cuts, cuts[1:])):
            x = list(start)
            x[root] += 1
            assert valid(x)
            word = [root]
            while tuple(x) != end:
                for i in range(n):
                    if x[i] >= end[i]:
                        continue
                    x[i] += 1
                    if valid(x):
                        word.append(i)
                        break
                    x[i] -= 1
                else:
                    raise AssertionError("stalled at a proper intermediate vector")
            assert len(word) * min(z) <= n * (n + 1) * max(z)
            before = tuple(a == b for a, b in zip(start, z))
            after = tuple(a == b for a, b in zip(end, z))
            if before == after:
                key = before, tuple(k * v % z[root] for v in z)
                repeated += int(key in patterns)
                assert patterns.setdefault(key, word) == word
                phases += 1
    print("prefix, regular rounds, repeated", tests, phases, repeated)


def star(m, d):
    n = m**d
    p = [m**(d - 1)] + [m**(d-1) - m**(d-1-j) for j in range(1, d)]
    assert gcd(n, *p) == 1
    raw = []
    for v in p:
        b, a = (n + v) // gcd(n, v), n // gcd(n, v)
        cap = a + b - 1
        x = b
        counts = []
        for k in range(n):
            uses = 0
            while x >= a:
                x -= a
                uses += 1
            assert uses == 1 + (k+1)*v//n - k*v//n
            assert x + b <= cap
            if k == n - 1:
                assert x == 0
            x += b
            counts.append(uses)
        raw.append(counts)
    steps = bytes(sum((v-1) << i for i, v in enumerate(row)) for row in zip(*raw))
    full = steps + steps[:m+2]
    assert len({full[i:i+m+2] for i in range(n)}) == n
    return n


if __name__ == "__main__":
    check_two()
    phase()
    for arity in range(2, 7):
        print("star", arity, sum(star(base, arity) for base in range(3, 9)))
