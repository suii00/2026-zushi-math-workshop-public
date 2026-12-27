"""Periods for Hamming non-expansive maps, arbitrary first displacement."""
from collections import Counter, defaultdict
from math import gcd, lcm
from random import Random

from perturb import direct, maps


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


def prefix_period(f, x, n):
    """Return zero for a transient point, its least period otherwise."""
    depth = max(2*n, n*n//2)
    columns = [0]*n
    for k in range(depth+1):
        for bit in bits(x):
            columns[bit.bit_length()-1] |= 1 << k
        if k < depth:
            x = f(x)
    mask = (1 << depth)-1

    def signed(a):
        a &= mask
        return min(a, a ^ mask)

    by_column = defaultdict(list)
    for i, c in enumerate(columns):
        by_column[signed(c)].append(i)
    takes_from = []
    for c in columns:
        choices = by_column[signed(c >> 1)]
        if not choices:
            return 0
        takes_from.append(choices.pop())
    period, seen = 1, set()
    for i, c in enumerate(columns):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            length += 1
            j = takes_from[j]
        # Every coordinate of this cycle has the same least period.
        # Test only divisors of 2*length, using the entire circular word.
        p = next(p for p in range(1, 2*length+1)
                 if 2*length % p == 0 and
                 (c ^ (c >> p)) & ((1 << (depth+1-p))-1) == 0)
        period = lcm(period, p)
    return period


def single_cycles(f, x):
    """Sufficient test. All changed coordinates must lie on different cycles."""
    y = f(x)
    used = 0
    order = 1
    for first in bits(x ^ y):
        bit, length = first, 0
        while True:
            if not bit or used & bit:
                return 0
            assert bit.bit_count() == 1
            used |= bit
            length += 1
            bit = y ^ f(x ^ bit)
            if bit == first:
                break
        order = lcm(order, 2*length)
    return order if f(x ^ used) == y ^ used else 0


def two_period(f, x, n):
    """Initial distance two. At most 2*n+2 evaluations."""
    y = x
    for p in range(1, n+1):
        y = f(y)
        if y == x:
            return p
    return single_cycles(f, x)


def verify(f, x, n):
    p = direct(f, x)
    assert prefix_period(f, x, n) == p
    r = (f(x) ^ x).bit_count()
    certificate = single_cycles(f, x)
    assert not certificate or certificate == p
    if r == 2:
        assert two_period(f, x, n) == p
        return p
    return None


def turn(x, n, negative):
    return ((x << 1) & ((1 << n)-1)) | ((x >> (n-1)) ^ negative)


def paired(x, a, b, negative):
    return turn(x & ((1 << a)-1), a, negative) | (turn(x >> a, b, negative) << a)


def witnesses():
    count = 0
    for a in range(2, 18):
        for b in range(a+1, 20):
            n = a+b
            f = lambda z: paired(z, a, b, 1)
            assert verify(f, 0, n) == 2*lcm(a, b)
            if gcd(a, b) != 1:
                continue
            # Two positive cycles. Collapse when the last bit in each is set.
            start = 1 | (1 << a)
            gate = (1 << (a-1)) | (1 << (n-1))
            g = lambda z: paired(z ^ gate if z & gate == gate else z, a, b, 0)
            assert not prefix_period(g, start, n)
            y = start
            for _ in range(a*b-1):
                assert g(y) == paired(y, a, b, 0)
                y = g(y)
            assert y == gate and g(y) == g(0) == 0
            count += 1
    print("quadratic examples", count)


def random_circuit(n, rng):
    # Single-bit negations, permutations and non-expansive two-bit gates.
    choices = [(1 << i, 1 << j) for i in range(n) for j in range(n) if i != j]
    gates = [(*rng.choice(choices), rng.randrange(6)) for _ in range(n)]

    def play(x):
        for a, b, gate in gates:
            i, j = bool(x & a), bool(x & b)
            if (gate == 0 and i and not j) or (gate == 1 and j and not i):
                x ^= a | b
            elif gate == 2 and i and j:
                x ^= a | b
            elif gate == 3:
                x ^= a
            elif gate == 4 and i != j:
                x ^= a | b
            elif gate == 5:
                x &= ~b
        return x

    return play


def main():
    for n in range(1, 4):
        count = 0
        two = Counter()
        for f in maps(n):
            for x in range(1 << n):
                result = verify(f.__getitem__, x, n)
                if result is not None:
                    two[result] += 1
                count += 1
        print("cube", n, "points", count, "distance two", dict(sorted(two.items())))
    rng = Random(28)
    for n in range(4, 16):
        for _ in range(100):
            verify(random_circuit(n, rng), rng.randrange(1 << n), n)
    print("other circuits", 1200)
    witnesses()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    main()
