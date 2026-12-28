"""Two normal directions. Test the intersection rule, then the adaptive queries."""
from itertools import product
from random import Random

from face_oracle import isometries
from face_small import decision, enters, groups, min_depth, restrictions


def solve(k, a, b, only_cross=False):
    # Inputs for the second normal direction are indexed by g(s).
    # Each oracle returns (s, destination) or (corrected base point, None).
    calls = 0

    def read(table, s):
        nonlocal calls
        calls += 1
        return table[s]

    def search(table, s, fixed):
        first = True
        while True:
            t, dest = read(table, s)
            if dest is not None:
                return s, fixed, dest, first
            bit = t ^ s
            if not bit or bit & fixed:
                return s, fixed, None, False
            s, fixed, first = t, fixed | bit, False

    end = (1 << k) - 1
    s, fixed, i, first = search(a, 0, 0)
    if i != 1:
        if only_cross:
            ok = False
        elif i == 0 and first and read(a, s ^ end)[1] == 0:
            ok = True
        else:
            ok = read(b, 0)[1] == 1 and read(b, end)[1] == 1
    else:
        t, fixed, j, first = search(b, s, fixed)
        if j == 1:
            ok = not only_cross and first and read(b, t ^ end)[1] == 1
        else:
            ok = j == 0 and (s == t or read(a, t)[1] == 1)
    assert calls <= k + 3
    return ok, calls


def exhaustive():
    rows = restrictions()
    pairs = list(product(rows, repeat=2))
    g = [3, 2, 1, 0]
    counts = {}
    for a, b in pairs:
        def norm(x):
            return (x & 3, (x >> 2).bit_length() - 1 if x >> 2 else None)
        left = [norm(i) for i in a]
        right = [norm(b[g[i]] ^ 3) for i in range(4)]
        result, used = solve(2, left, right)
        assert result != enters(g, a, b)
        counts[used] = counts.get(used, 0) + 1
    print("antipode", sorted(counts.items()))
    cross = [(a, b) for a, b in pairs if max(b) < 8 and all(y < 4 or y >= 8 for y in a)]
    cross_a = [a for a in rows if all(y < 4 or y >= 8 for y in a)]
    cross_b = [b for b in rows if max(b) < 8]
    assert cross == list(product(cross_a, cross_b))
    assert len(cross_a) == len(cross_b)
    assert groups(cross_a) == groups(cross_b)
    tests = groups([a + b for a, b in cross])
    count = 0
    for g in isometries(2):
        if not all(g[g[s]] == s for s in range(4)):
            continue
        yes = sum(1 << idx for idx, (a, b) in enumerate(cross) if enters(g, a, b))
        assert min_depth(len(cross), tests, yes) == 5
        decision(len(cross_a), groups(cross_a), yes, 5)
        count += 1
    print("involutions", count, "cross pairs", len(cross), "depth", 5)


def random_table(k, target, rng):
    order = rng.sample(range(k), k)[:rng.randrange(k + 1)]
    hidden = rng.randrange(1 << k)
    out = []
    for x in range(1 << k):
        for j in order:
            if (hidden ^ x) >> j & 1:
                out.append((x ^ (1 << j), None))
                break
        else:
            out.append((x, target))
    return out


def main():
    assert __debug__
    exhaustive()
    rng = Random(629)
    count = 0
    for k in range(1, 11):
        for i, j in product((0, 1, None), repeat=2):
            for _ in range(100):
                a, b = random_table(k, i, rng), random_table(k, j, rng)
                hits = any(x[1] == 1 and y[1] == 0 for x, y in zip(a, b))
                assert solve(k, a, b, only_cross=True)[0] == hits
                fixed = all(x[1] == 0 for x in a) or all(y[1] == 1 for y in b)
                assert solve(k, a, b)[0] == (hits or fixed)
                count += 1
    print("mixed examples", count)


if __name__ == "__main__":
    main()
