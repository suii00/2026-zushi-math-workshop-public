"""PhaseRoutes.md. Infer a signed permutation using rows of outputs only."""
from itertools import product
from math import gcd, lcm
from random import Random

from transport import advance


def route(b, drive, start):
    p = len(drive)
    seen = {}
    turns = []
    x = start
    while x not in seen:
        seen[x] = len(turns)
        row = []
        for mask in drive:
            x, a = advance(b, x, mask)
            row.append(a)
        turns.append(row)
    keys = list(seen)[seen[x]:]
    turns = turns[seen[x]:]
    m = len(keys)
    if m == 1:
        return 1, 0, 0, [], []
    varying = {i for i in range(b) if any((y ^ x) >> i & 1 for y in keys)}
    q = len(varying)
    gaps = set()
    mass = 0
    for h, column in enumerate(zip(*turns)):
        values = sorted(set(column))
        if len(values) == 1:
            continue
        gaps.update(set(values)-{0})
        mass += values[-1]-values[0]
    assert mass == p*q
    # Map *positions*, verifying the values on all phases at once.
    prior = set()
    for h in range(-b, 0):
        values = sorted({row[h % p] for row in turns})
        prior.difference_update(h+j for j in values[:-1])
        prior.update(h+j for j in values[1:])
    assert {x for x in prior if x >= 0} == varying
    paths = {i: (i, 0) for i in varying}
    count = 0
    for h, column in enumerate(zip(*turns)):
        values = sorted(set(column))
        incoming = {}
        for u, v in zip(values, values[1:]):
            origin, flip = paths.pop(h+u)
            incoming[h+v] = origin, flip ^ int(not u)
            count += not u
        assert incoming.keys().isdisjoint(paths)
        paths.update(incoming)
        assert all(i > h for i in paths)
    perm = {i: (k-p, z) for k, (i, z) in paths.items()}
    assert {j for j, _ in perm.values()} == varying == perm.keys()
    for i, (j, sign) in perm.items():
        for a, c in zip(keys, keys[1:]+keys[:1]):
            assert ((a >> i) ^ (c >> j)) & 1 == sign
    g = gcd(*gaps)
    same = len({i & -i for i in gaps}) == 1
    periods = []
    remaining = set(varying)
    while remaining:
        a = i = min(remaining)
        length = parity = 0
        while i in remaining:
            remaining.remove(i)
            i, sign = perm[i]
            length += 1
            parity ^= sign
        assert a == i and length*p % g == 0
        if same:
            assert length*p//g % 2 == parity
        periods.append((length, parity))
    assert sum(z for _, z in periods) % 2 == count % 2
    assert lcm(*(a*(1+z) for a, z in periods)) % m == 0
    if same and not (p//gcd(g, p)) % 2:
        assert all(not z for _, z in periods)
        assert all(not (a ^ x).bit_count() % 2 for a in keys)
    if len(gaps) == 1:
        assert 2*g//gcd(2*g, p) % m == 0
        assert not (p//gcd(p, g)) % 2 or m % 2 == 0
        assert all(a == g//gcd(p, g) for a, _ in periods)
    return m, q, count, sorted(periods), sorted(gaps)


def single():
    cases = 0
    for d in range(1, 26):
        for p in range(1, 31):
            drive = [1 << d]*p
            for r in range(1, d+1, 2):
                if d % r:
                    continue
                a = d//r
                seed = sum(1 << i for i in range(d) if i//a % 2)
                m = route(d, drive, seed)[0]
                assert m == 2*a//gcd(2*a, p)
                cases += 1
    print("single", cases)


def main():
    tests = active = 0
    for b in range(1, 5):
        for p in range(1, 4):
            for drive in product(range(2 << b), repeat=p):
                for x in range(1 << b):
                    result = route(b, drive, x)
                    tests += 1
                    active += result[0] > 1
    print("all", tests, active)
    rng = Random(513)
    total = active = 0
    for b in range(2, 39):
        for _ in range(400):
            drive = [rng.getrandbits(b+1) & rng.getrandbits(b+1) & ~1
                     for _ in range(1+rng.randrange(24))]
            result = route(b, drive, rng.getrandbits(b))
            active += result[0] > 1
            total += 1
    print("random", total, active)
    single()
    print("two", route(3, [0, 8, 8, 10], 0))
    from third_orbit import B, CYCLE, inputs_and_outputs
    print("height 42", route(B, inputs_and_outputs()[0], CYCLE[0]))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()
