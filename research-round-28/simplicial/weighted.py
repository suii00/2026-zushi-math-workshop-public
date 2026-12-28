"""Finite checks for shrinking Hamming distance to a moving edge."""
from itertools import combinations, product


def verify(f, m):
    assert (f[0], f[1]) == (0, 1)
    n = 2 << m
    for x in range(n):
        for i in range(m + 1):
            assert (f[x] ^ f[x ^ (1 << i)]).bit_count() <= 1
    live = [sum(f[(2 << i) | s] >= 2 for i in range(m)) for s in (0, 1)]
    for r in range(1, m + 1):
        for x in range(n):
            u, s = divmod(x, 2)
            if u.bit_count() <= r and live[s] < r:
                assert (f[x] >> 1).bit_count() < r
    return live


def enumerate_maps(m):
    n = 2 << m
    f = [0, 1]

    def extend(x):
        if x == n:
            verify(f, m)
            yield 1
            return
        prev = [f[x ^ (1 << i)] for i in range(m + 1) if x >> i & 1]
        for v in range(n):
            if all((v ^ w).bit_count() <= 1 for w in prev):
                f.append(v)
                yield from extend(x + 1)
                f.pop()
    return sum(extend(2))


def sharp(m, pair):
    f = []
    for x in range(2 << m):
        u, s = divmod(x, 2)
        miss = int(bool(u & ~pair[s]))
        length = u.bit_count() - miss
        f.append((s ^ miss) | (2 * ((1 << length) - 1)))
    assert verify(f, m) == [a.bit_count() for a in pair]
    for x, y in enumerate(f):
        u, s = divmod(x, 2)
        assert (y >> 1).bit_count() == u.bit_count() - int(bool(u & ~pair[s]))
        for i in range(m + 1):
            assert (y ^ f[x ^ (1 << i)]).bit_count() == 1
    for s in (0, 1):
        assert sum(1 << i for i in range(m) if f[(2 << i) | s] >= 2) == pair[s]


def backward(m, tape):
    full = (1 << m) - 1
    live, r = [full, full], 1
    for pair in reversed(tape):
        for side, op in enumerate(pair):
            old = live[side]
            live[side] = sum(1 << j for j, dest in enumerate(op) if dest >= 0 and old >> dest & 1)
        if max(s.bit_count() for s in live) < r:
            if r == m:
                return True
            r += 1
            live = [full, full]
    return False


def exhaustive(m, tape):
    n = len(tape)
    for cuts in combinations(range(n), m):
        ok = True
        for r, a, b in zip(range(m, 0, -1), cuts, cuts[1:] + (n,)):
            for side in (0, 1):
                indices = list(range(m))
                for pair in tape[a:b]:
                    indices = [pair[side][i] for i in indices if i >= 0]
                if sum(i >= 0 for i in indices) >= r:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return True
    return False


def check_tapes(m, lengths, symmetric):
    actions = list(product(range(-1, m), repeat=m))
    pairs = [(a, a) for a in actions] if symmetric else list(product(actions, repeat=2))
    count = yes = 0
    for t in lengths:
        for tape in product(pairs, repeat=t):
            good = backward(m, tape)
            assert good == exhaustive(m, tape)
            yes += good
            count += 1
    print("directions", m, "symmetric", symmetric, "tapes", count, "success", yes)


def main():
    assert __debug__
    print("maps", *(enumerate_maps(m) for m in (1, 2)))
    count = 0
    for m in range(1, 6):
        for pair in product(range(1 << m), repeat=2):
            sharp(m, pair)
            count += 1
    print("sharp examples", count)
    assert backward(2, [(a, a) for a in [(0, 0), (0, -1), (-1, -1)]])
    check_tapes(2, (2, 3), False)
    check_tapes(2, (4, 5), True)
    check_tapes(3, (2, 3), True)


if __name__ == "__main__":
    main()
