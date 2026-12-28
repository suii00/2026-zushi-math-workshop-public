"""Single-step identity, finite lower bound, and equality cases for greedy matching."""
from itertools import product
from math import gcd
from random import Random


def advance(b, x, allowed):
    gaps = [j for j in range(b + 1) if allowed >> j & 1 and not x >> j & 1]
    if x & 1 or not gaps:
        return x >> 1, 0
    g = min(gaps)
    return (x | (1 << g)) >> 1, g


def potential(b, e):
    return sum(i + 1 for i in range(b) if e >> i & 1)


def steps(b):
    n = 1 << b
    phi = [potential(b, i) for i in range(n)]
    count = 0
    for allowed in range(2 * n):
        images = [advance(b, x, allowed) for x in range(n)]
        for i, j in product(range(n), repeat=2):
            x, a = images[i]
            y, c = images[j]
            e, f = i ^ j, x ^ y
            r, s = e.bit_count(), f.bit_count()
            assert s <= r
            assert abs(a - c) == r + phi[f] - phi[e] + 2 * max(a, c) * (s < r)
            count += 1
    return count


def intervals():
    rng = Random(602)
    tests = 0
    for b in range(1, 25):
        for _ in range(50):
            x, y = rng.randrange(1 << b), rng.randrange(1 << b)
            total = 0
            for length in range(1, 4 * b + 1):
                allowed = rng.randrange(2 << b)
                x, a = advance(b, x, allowed)
                y, c = advance(b, y, allowed)
                total += abs(a - c)
                r = (x ^ y).bit_count()
                assert total >= r * (length - b + r)
                tests += 1
    return tests


def sharp(labels):
    assert len(labels) & 1
    b = max(labels)
    drive = []
    for g in labels:
        drive += [1 << g] + [0] * (g - 1)
    x, y = 0, 1
    counts = [0] * (b + 1)
    total = 0
    for allowed in drive:
        x, a = advance(b, x, allowed)
        y, c = advance(b, y, allowed)
        assert (x ^ y).bit_count() == 1
        counts[a] += 1
        counts[c] += 1
        total += abs(a - c)
    assert (x, y) == (1, 0)
    assert total == sum(g * counts[g] for g in range(1, b + 1)) == len(drive)
    assert counts[1:] == [labels.count(g) for g in range(1, b + 1)]


def recurrent(b, maps, x):
    seen = {}
    path = []
    while x not in seen:
        seen[x] = len(path)
        choices = []
        for transition in maps:
            x, k = transition[x]
            choices.append(k)
        path.append((x, choices))
    cycle = path[seen[x]:]
    p, m = len(maps), len(cycle)
    r = (cycle[0][0] ^ cycle[-1][0]).bit_count()
    out = [d for _, row in cycle for d in row]
    pairs = list(zip(out, out[p:] + out[:p]))
    assert sum(abs(a - c) for a, c in pairs) == p * m * r
    labels = {d for pair in pairs if pair[0] != pair[1] for d in pair if d}
    assert bool(labels) == bool(r)
    mass = sum(d for d in out if d in labels)
    assert 2 * mass >= p * m * r
    if r == 1:
        assert m % 2 == 0
        half = p * m // 2
        assert half % gcd(*labels) == 0
        values = {d & -d for d in labels}
        if len(values) == 1:
            assert (half & -half) in values
        assert sum(abs(a - c) for a, c in pairs[:half]) == half
    return r


def periodic():
    total = adjacent = 0
    for b in range(1, 5):
        n = 1 << b
        choices = [[advance(b, x, allowed) for x in range(n)]
                   for allowed in range(n * 2)]
        for p in range(1, 4):
            for maps in product(choices, repeat=p):
                for x in range(n):
                    total += 1
                    adjacent += recurrent(b, maps, x) == 1
    print("periodic inputs with initial state", total, "adjacent", adjacent)

def main():
    assert __debug__
    print("transitions", sum(steps(b) for b in range(1, 8)))
    print("intervals", intervals())
    for b in range(1, 65):
        sharp([b])
        sharp(list(range(1, b + 1)) + ([1] if b % 2 == 0 else []))
    print("sharp examples", 128)
    periodic()


if __name__ == "__main__":
    main()
