"""Colour jumps by following either a peg or a vacancy, then replay the subwords."""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random

from check_removal_swap import exchange, members, replay


def split(start, moves, fixed, ends):
    # One node per move. The last k nodes are precoloured by the k terminal sets.
    n, k = len(moves), len(ends)
    to = [None] * n
    initial = {}
    # For each fixed site we track a vacancy. For other sites we track a peg.
    live = {bit: None for bit in bits(start ^ fixed)}

    def consume(bit, node):
        old = live.pop(bit)
        if old is None:
            initial[bit] = node
        elif bit & fixed:
            assert to[node] is None
            to[node] = old
        else:
            assert to[old] is None
            to[old] = node

    for i, (take, put) in enumerate(moves):
        assert not (take & put) and put.bit_count() == 1
        for v in bits(take & ~fixed):
            consume(v, i)
        if put & fixed:
            consume(put, i)
        for v in bits((take & fixed) | (put & ~fixed)):
            assert v not in live
            live[v] = i
    for b, end in enumerate(ends):
        assert not (end & fixed)
        for v in bits(end):
            consume(v, n + b)
    assert not live

    # A walk stops at a prescribed colour, a free endpoint, or its own cycle.
    colours = [None] * n + list(range(k))
    cycles = 0
    for i in range(n):
        trail = set()
        while i is not None and colours[i] is None and i not in trail:
            trail.add(i)
            i = to[i]
        cycles += i in trail
        colour = 0 if i is None or i in trail else colours[i]
        for j in trail:
            colours[j] = colour
    starts, parts = [fixed] * k, [[] for _ in ends]
    for bit, i in initial.items():
        starts[colours[i]] ^= bit
    for i, move in enumerate(moves):
        parts[colours[i]].append(move)
    assert Counter(moves) == sum(map(Counter, parts), Counter())
    assert sorted(v for s in starts for v in bits(s ^ fixed)) == sorted(bits(start ^ fixed))
    for s, seq, t in zip(starts, parts, ends):
        assert replay(s, 0, 0, seq)[0] == members(t | fixed)
    return starts, parts, cycles


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def late(start, moves, a, b):
    # Original word: A, moves, B. Split the interval before B into two plays.
    end = start ^ a
    for take, put in moves:
        end ^= take | put
    starts, (first, last), cycles = split(start ^ a, moves, a, (b ^ a, end ^ b))
    assert starts[0] & starts[1] == 0 and starts[0] | starts[1] == start
    # An empty first extraction makes exchange implement lifting to a superset.
    prefix = exchange(start, 0, first, b)
    assert prefix[-1] == "A"
    new = prefix[:-1] + last + ["A"]
    assert replay(start, a, b, new) == (members(end ^ b), "BA", Counter(moves))
    return cycles


def enumerate_jumps(n):
    full = 2**n - 1
    total = cycles = 0

    def visit(start, pos, seq):
        nonlocal total, cycles
        # A is filled at the end of the interval and vacant at its start.
        for a in subsets(pos & ~start):
            for rest in [0, *subsets(pos ^ a)]:
                total += 1
                cycles += late(start | a, seq, a, a | rest)
        for x, y in combinations(bits(pos), 2):
            for z in bits(full ^ pos):
                visit(start, pos ^ x ^ y ^ z, seq + [(x | y, z)])

    for s in range(full + 1):
        visit(s, s, [])
    print("jumps", n, total, "cycles", cycles)


def subsets(mask):
    t = mask
    while t:
        yield t
        t = (t - 1) & mask


def general():
    rng = Random(27013)
    full = (1 << 16) - 1
    cycles = 0
    for _ in range(10000):
        start = pos = rng.randrange(full + 1)
        seq = []
        for _ in range(40):
            if pos == full:
                break
            take = rng.choice((0, 1, 2, 3))
            p = sum(rng.sample(list(bits(pos)), min(pos.bit_count(), take)))
            c = rng.choice(list(bits(full ^ pos)))
            seq.append((p, c))
            pos ^= p | c
        fixed = pos & rng.randrange(full + 1)
        ends = [0] * 5
        for v in bits(pos ^ fixed):
            ends[rng.randrange(5)] |= v
        cycles += split(start, seq, fixed, ends)[2]
    print("general", 10000, "cycles", cycles)


def limits():
    # Non-nested A,B. Even allowing arbitrary directed triples on this path
    # (both directions along each length-two subpath) does not help.
    # Vertex order 0,1,2,3,4. A=2, B=0. First remove 2.
    a, b = 4, 1
    seq = [(24, 4), (6, 8)]
    assert replay(31, a, b, ["A", *seq, "B"])[0] == {3}
    path = [(1 << i | 1 << j, 1 << k) for i, j, k in permutations(range(5), 3)
            if abs(i - j) == abs(j - k) == 1]
    assert all(move in path for move in seq)
    states = {31 ^ b}
    for _ in range(2):
        states = {s ^ take ^ put for s, (take, put) in product(states, path)
                  if s & (take | put) == take}
    assert 8 | a not in states
    print("path checked", sorted(states))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    for size in range(3, 8):
        enumerate_jumps(size)
    general()
    limits()
