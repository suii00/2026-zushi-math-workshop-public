"""Problem 13. Check compressed unbounded runs against direct search and binary examples."""

from itertools import combinations, product
from random import Random

from forest import decompose, unbounded


def inspect(moves, counts, x, target, slp, start):
    """Independent verification by minima and counts on SLP nodes."""
    n, m = len(x), len(moves)
    rows = []
    for idx, rule in enumerate(slp.rules):
        assert len(rule) <= 2
        if not rule:
            entry = (0,)*m, (0,)*n, (0,)*n
        elif len(rule) == 1:
            a, = rule
            assert 0 <= a < m
            p, out = moves[a]
            used = tuple(int(a == j) for j in range(m))
            diff = tuple(z-int(v == p) for v, z in enumerate(out))
            entry = used, diff, tuple(min(0, v) for v in diff)
        else:
            u, v = rule
            assert 0 <= u < idx and 0 <= v < idx
            c, d, low = rows[u]
            e, f, small = rows[v]
            entry = (tuple(a+b for a, b in zip(c, e)),
                     tuple(a+b for a, b in zip(d, f)),
                     tuple(min(a, b+c) for a, b, c in zip(low, d, small)))
        rows.append(entry)
    used, diff, low = rows[start]
    assert used == tuple(counts)
    assert all(y+d == t and y+l >= 0 for y, d, t, l in zip(x, diff, target, low))


def direct(moves, counts, x):
    if not any(counts):
        return True
    for i, ((p, out), c) in enumerate(zip(moves, counts)):
        if c and x[p]:
            nxt = tuple(x[v]+out[v]-int(p == v) for v in range(len(x)))
            tail = counts[:i]+(c-1,)+counts[i+1:]
            if direct(moves, tail, nxt):
                return True
    return False


def target_of(moves, counts, x):
    t = list(x)
    for (p, out), c in zip(moves, counts):
        t[p] -= c
        for v, k in enumerate(out):
            t[v] += k*c
    return tuple(t)


def check(moves, counts, x, possible):
    t = target_of(moves, counts, x)
    try:
        slp, start = unbounded(moves, counts, x, t)
    except ValueError:
        assert not possible
        return 0
    assert possible
    inspect(moves, counts, x, t, slp, start)
    return len(slp.rules)


def main():
    for n, maximum, types in [(2, 2, 3), (3, 1, 3)]:
        actions = [(p, out) for p in range(n) for out in product(range(maximum+1), repeat=n)
                   if not out[p]]
        total = good = 0
        for moves in combinations(actions, types):
            for counts in product((1, 2), repeat=types):
                for x in product((0, 1), repeat=n):
                    possible = direct(moves, counts, x)
                    check(moves, counts, x, possible)
                    good += possible
                    total += 1
        print("direct", n, good, total)

    rng = Random(32137)
    for _ in range(360):
        n = rng.randrange(2, 7)
        moves, counts = [], []
        for p in range(n):
            for _ in range(rng.randrange(1, 4)):
                moves.append((p, tuple(0 if v == p else rng.randrange(4) for v in range(n))))
                counts.append(rng.randrange(1, 2**rng.randrange(1, 24)))
        demand = target_of(moves, counts, (0,)*n)
        x = tuple(1+max(0, -v) for v in demand)
        check(moves, counts, x, True)
    print("generated", 360)

    # A single very long closed derivation with a large side forest.
    m = 2**120
    q = 2**90+1
    moves = ((0, (0, q)), (1, (2, 0)), (0, (0, 0)))
    counts = (m, q*m, (2*q-1)*m)
    x = (1, 0)
    rules = check(moves, counts, x, True)
    _, _, rings = decompose(moves, counts, x, x)
    assert any(r.copies > 2**119 for r in rings)
    print("large", sum(counts).bit_length(), "bits", rules, "rules")
    assert rules < 1000


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    main()
