"""Hamming-nonexpansive maps with a prescribed two-cycle on one edge."""
from itertools import product

# A state (s,u) is 2*u+s. The first bit is orientation.


def touching(m):
    return tuple((1 << (i+1))+s for i in range(m) for s in (0, 1))


def check_edges(m, f):
    for x in range(2 << m):
        for i in range(m+1):
            assert (f(x) ^ f(x ^ (1 << i))).bit_count() <= 1


def time_to_edge(x, f):
    seen = set()
    while x >= 2 and x not in seen:
        seen.add(x)
        x = f(x)
    return len(seen) if x < 2 else None


def inspect(m, f):
    assert (f(0), f(1)) == (1, 0)
    check_edges(m, f)
    times = [time_to_edge(x, f) for x in range(2 << m)]
    outside = {x: times[x] for x in touching(m)}
    assert (None in outside.values()) == (None in times)
    if None in times:
        return None
    groups = [sorted((t for x, t in outside.items() if x % 2 == s), reverse=True)
              for s in (0, 1)]
    order = [max(a, b) for a, b in zip(*groups)]
    assert order[0] <= 2*m - int(m % 2 == 0)
    assert all(t <= 2*(m-i) for i, t in enumerate(order))
    for x in range(2 << m):
        distance = (x >> 1).bit_count()
        assert times[x] <= sum(order[:distance])
    return order[0], max(times)


def enumerate_maps(m):
    # Enumerate every extension by testing edges to earlier vertices.
    f = [1, 0]
    n = 2 << m

    def extend(x):
        if x == n:
            yield inspect(m, f.__getitem__)
            return
        pred = [f[x ^ (1 << i)] for i in range(m+1) if x & (1 << i)]
        for val in range(n):
            if all((p ^ val).bit_count() <= 1 for p in pred):
                f.append(val)
                yield from extend(x+1)
                f.pop()
    yield from extend(2)


def long_path(m, z):
    s, u = z & 1, z >> 1
    if u.bit_count() != 1:
        return 1-s
    i = u.bit_length()-1
    t = int(m % 2 == 0)
    if i == m-1 and s == (m + m - t - 1) % 2:
        return s
    j = i+1 if i < m-1 else t
    return (1 << (j+1)) + (1-s)


def rotate(m, z):
    s, u = z & 1, z >> 1
    v = u & 1
    return 2*(u >> 1) + ((s & v) << m) + int(not (s or v))


def adversary(m):
    # One orientation per direction on the first query. Toggle each possible
    # unexamined second answer and confirm both completions.
    for first in product((0, 1), repeat=m):
        def value(x, extra):
            s, u = x & 1, x >> 1
            if u.bit_count() != 1:
                return 1-s
            i = u.bit_length()-1
            return x ^ 1 if s == first[i] or i == extra else s
        assert inspect(m, lambda x: value(x, -1)) is not None
        for i in range(m):
            assert inspect(m, lambda x: value(x, i)) is None
            changes = [x for x in range(2 << m) if value(x, -1) != value(x, i)]
            assert changes == [(1 << (i+1)) + (1-first[i])]


def main():
    for m in (1, 2):
        rows = list(enumerate_maps(m))
        good = [r for r in rows if r is not None]
        print("dimension", m+1, "maps", len(rows), "attracting", len(good),
              "maxima", *(max(col) for col in zip(*good)))
    for m in range(1, 7):
        adversary(m)
    print("query adversary verified through dimension 7")
    for m in range(1, 11):
        k, _ = inspect(m, lambda x: long_path(m, x))
        assert k == 2*m - int(m % 2 == 0)
    print("sharp neighborhood bound verified through dimension 11")
    for m in range(1, 32, 2):
        f = lambda z: rotate(m, z)
        z = 1 + sum(2 << i for i in range(0, m, 2))
        t = m*(m+3)//2
        assert time_to_edge(z, f) == t
        if m <= 9:
            assert inspect(m, f)[1] >= t
    print("rotation verified for odd m through 31, last time", t)


if __name__ == "__main__":
    main()
