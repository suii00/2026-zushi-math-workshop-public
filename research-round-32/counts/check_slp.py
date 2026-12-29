"""Problem 13. Tests of the SLP construction via direct search and an independent index."""

from itertools import combinations, product
from random import Random

from slp import marks, schedule
from slp_verify import Index


def target_of(moves, counts, x):
    t = list(x)
    for (p, out), c in zip(moves, counts):
        t[p] -= c
        for v, k in enumerate(out):
            t[v] += k*c
    return tuple(t)


def direct(moves, counts, x, b):
    if not any(counts):
        return True
    for a, ((p, out), r) in enumerate(zip(moves, counts)):
        if r and x[p]:
            nxt = tuple(x[v]+out[v]-int(p == v) for v in range(len(x)))
            tail = counts[:a]+(r-1,)+counts[a+1:]
            if all(z <= k for z, k in zip(nxt, b)) and direct(moves, tail, nxt, b):
                return True
    return False


def direct_marks(moves, counts, t, b):
    active = sorted({p for (p, _), r in zip(moves, counts) if r})
    found = []
    for size in range(1, len(active)+1):
        for group in combinations(active, size):
            e = sum(r for (p, out), r in zip(moves, counts)
                    if p not in group and any(out[v] for v in group))
            if e+int(any(t[v] < b[v] for v in group)) == 1:
                if not any(m.issubset(group) for m in found):
                    found.append(frozenset(group))
    return set(found)


def inspect(args, index):
    moves, counts, x, t, b = args
    state, used = tuple(x), [0]*len(counts)
    for j in range(sum(counts)):
        a, before, after = index.at(j)
        assert before == state
        assert index.prefix(j) == (state, tuple(used))
        assert index.select(a, used[a]) == j
        p, out = moves[a]
        assert state[p] > 0
        state = tuple(k+state[v]-int(p == v) for v, k in enumerate(out))
        used[a] += 1
        assert all(0 <= k <= cap for k, cap in zip(state, b))
        assert state == after
    assert state == tuple(t) and used == list(counts)
    assert index.prefix(sum(counts)) == (tuple(t), tuple(counts))


def small():
    for n, cap in [(2, 2), (3, 1)]:
        b = (cap,)*n
        actions = [(p, out) for p in range(n) for out in product(range(cap+1), repeat=n)
                   if not out[p]]
        total = good = 0
        for moves in combinations(actions, 3):
            for counts in product((1, 2), repeat=3):
                for x in product(range(cap+1), repeat=n):
                    possible = direct(moves, counts, x, b)
                    good += possible
                    total += 1
                    args = moves, counts, x, target_of(moves, counts, x), b
                    try:
                        program = schedule(*args)
                    except ValueError:
                        assert not possible
                        continue
                    assert possible
                    inspect(args, Index(*args, *program))
                    assert set(marks(*args)) == direct_marks(moves, counts, args[3], b)
        print("direct", n, good, total)


def read_slots(index, args, rng):
    moves, counts, x, t, b = args
    length = sum(counts)
    assert index.prefix(0) == (tuple(x), (0,)*len(moves))
    assert index.prefix(length) == (tuple(t), tuple(counts))
    for j in [0, length-1]+[rng.randrange(length) for _ in range(12)]:
        a, before, after = index.at(j)
        state, used = index.prefix(j)
        assert state == before == target_of(moves, used, x)
        assert index.select(a, used[a]) == j
        assert index.prefix(j+1)[0] == after
        p, out = moves[a]
        assert before[p]
        assert after == tuple(before[v]+z-int(v == p) for v, z in enumerate(out))
        assert all(0 <= z <= k for z, k in zip(after, b))


def branches():
    rng = Random(321342)
    n = 2**110
    stats = set()
    total = 0

    def run(moves, counts, x, b, label):
        nonlocal total
        args = moves, counts, x, target_of(moves, counts, x), b
        log = set()
        rules, top = schedule(*args, stats=log)
        index = Index(*args, rules, top)
        read_slots(index, args, rng)
        assert label in log
        assert len(rules) < 10000
        stats.update(log)
        total += 1
        return index

    # High SCCs need both a positive vertex and a vacancy.
    cycle = [(p, tuple(int(i == (p+1) % 4) for i in range(4))) for p in range(4)]
    for x in product((0, 1), repeat=4):
        if 0 < sum(x) < 4:
            run(cycle, (n,)*4, x, (1,)*4, "cycle")

    # Two direct children, one of which is a descendant of the other.
    for u, v in product(range(4), repeat=2):
        run(((0, (0, 3, 2)), (1, (0, 0, 2)), (2, (0, 0, 0))),
            (n, 3*n, 8*n), (n, u, v), (n, 3, 3), "root")

    # Activate a full SCC. Then move the last mark of a minimal set.
    run(((0, (0, 1)), (1, (1, 0)), (0, (0, 0))), (n, n, n),
        (n, n), (n, n), "activate")
    run(((0, (0, 1)), (1, (n, 0))), (n, 1), (1, 0), (n, n), "transfer")

    # A side branch returns to its parent with a different move there.
    run(((0, (0, 1, 1)), (1, (1, 0, 0)), (2, (1, 0, 0)), (0, (0, 0, 0))),
        (n,)*4, (1, 0, 1), (2, 1, 1), "cycle")
    # A spine vertex also receives the growing exit count.
    run(((0, (0, 2)), (1, (1, 0))), (n, n), (1, 0), (1, n+1), "cycle")
    # High powers and a forced block decomposition.
    q = 2**80+1
    index = run(((0, (0, q)), (1, (1, 0)), (1, (0, 0))),
                (n, n, (q-1)*n), (1, 0), (1, q), "cycle")
    for slot in [0, n-1]+[rng.randrange(n) for _ in range(256)]:
        j = slot*(q+1)
        assert index.select(0, slot) == j
        assert index.at(j) == (0, (1, 0), (0, q))
        assert index.at(j+q)[2] == (1, 0)
    print("branches", total, sorted(stats))
    print("binary", index.length.bit_length(), len(index.rules), 258)


def generated():
    rng = Random(321343)
    # A closed multiset on a directed cycle, with all branch outputs balanced
    # by drains. Each initial component is positive and below capacity.
    samples = 48
    largest = 0
    for _ in range(samples):
        n, q = rng.randrange(2, 6), 2**rng.randrange(11, 61)
        moves, counts = [], []
        for p in range(n):
            out = [0 if p == v else rng.randrange(3) for v in range(n)]
            out[(p+1) % n] += 1
            moves.append((p, tuple(out)))
            counts.append(q)
        for p, k in enumerate(target_of(moves, counts, (0,)*n)):
            if k:
                moves.append((p, (0,)*n))
                counts.append(k)
        b = tuple(rng.randrange(3, 7) for _ in range(n))
        x = tuple(rng.randint(1, k-1) for k in b)
        args = moves, counts, x, x, b
        rules, top = schedule(*args)
        read_slots(Index(*args, rules, top), args, rng)
        largest = max(largest, len(rules))
    print("generated", samples, largest)


def irregular():
    """Different scales of multiplicity and changing terminal values."""
    rng = Random(421765)
    samples, largest = 300, 0
    for _ in range(samples):
        n = rng.randrange(2, 7)
        x, t, b, moves, counts = [], [], [], [], []
        for p in range(n):
            for _ in range(1+rng.randrange(2)):
                out = [0]*n
                for _ in range(1+rng.randrange(3)):
                    v = rng.randrange(n)
                    if p != v:
                        out[v] += rng.randrange(1, 4)
                moves.append((p, tuple(out)))
                counts.append(rng.choice([1, 2, rng.randrange(1, 2**rng.randrange(31, 80))]))
        for v, gain in enumerate(target_of(moves, counts, (0,)*n)):
            if gain > 0:
                drained = rng.choice([0, gain, rng.randrange(1, gain+1)])
                if drained:
                    moves.append((v, (0,)*n))
                    counts.append(drained)
                    gain -= drained
            high = max(z[v] for p, z in moves)
            common = rng.randrange(1, 5)
            x.append(common+max(-gain, 0))
            t.append(common+max(gain, 0))
            b.append(max(high, x[-1], t[-1]+1)+rng.randrange(3))
        args = moves, counts, x, t, b
        rules, top = schedule(*args)
        read_slots(Index(*args, rules, top), args, rng)
        largest = max(largest, len(rules))
    print("irregular", samples, largest)


def negative():
    # Same two endpoint states allow invalid prefixes with the right counts.
    args = ((0, (0, 1)), (1, (1, 0))), (2, 1), (1, 0), (0, 1), (1, 1)
    no = [(((0,), (1,), (0, 0), (2, 1)), 3),
          (((0,), (1,), (1, 0), (2, 0)), 3),
          (((0,),), 0),
          (((2,),), 0),
          (((0,), (1, 0)), 1)]
    for program in no:
        try:
            Index(*args, *program)
        except ValueError:
            continue
        raise AssertionError("Invalid grammar accepted")
    # An unseeded cycle and a full one, with exponentially many prescribed moves.
    n = 2**155
    for x in [(0, 0), (1, 1)]:
        try:
            schedule(args[0], (n, n), x, x, (1, 1))
        except ValueError:
            continue
        raise AssertionError("Impossible count vector accepted")
    print("rejected", len(no), 2)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    small()
    branches()
    generated()
    irregular()
    negative()
