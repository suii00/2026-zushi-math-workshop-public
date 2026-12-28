"""An oracle for Hamming cube maps that preserve an isometric face."""
from itertools import permutations
from math import gcd


def isometries(k):
    for perm in permutations(range(k)):
        for flips in range(1 << k):
            yield [flips ^ sum(((s >> i) & 1) << dest for i, dest in enumerate(perm))
                   for s in range(1 << k)]


def all_maps(k, m):
    # Restrict the base face to the identity, order the other vertices above it.
    n = 1 << (k + m)
    f = list(range(1 << k))

    def extend(x):
        if x == n:
            yield tuple(f)
            return
        pred = [f[x ^ (1 << i)] for i in range(k + m) if x >> i & 1]
        for val in range(n):
            if all((val ^ p).bit_count() <= 1 for p in pred):
                f.append(val)
                yield from extend(x + 1)
                f.pop()
    yield from extend(len(f))


def query_face(k, q, u):
    # q(s, u) gives the image after canceling the known isometry on the base.
    s = forced = calls = 0
    r = u.bit_count()
    while True:
        t, v = q(s, u)
        calls += 1
        if v.bit_count() == r:
            assert t == s
            break
        diff = t ^ s
        if diff.bit_count() != r - v.bit_count() or forced & diff:
            assert calls <= k + 1
            return {}
        forced |= diff
        s = t
    for j in range(k):
        bit = 1 << j
        if not bit & forced:
            _, w = q(s ^ bit, u)
            calls += 1
            if w.bit_count() < r:
                forced |= bit
    assert calls <= k + 1
    return {t: v for t in range(1 << k) if not (t ^ s) & forced}


def survival(k, m, g, faces):
    choices = list(range(1 << k))
    old = [set(choices) for _ in range(m)]
    for steps in range(1, (k + 1) * m + 1):
        new = [{s for s, v in face.items() if g[s] in old[v.bit_length() - 1]}
               for face in faces]
        if not any(new):
            return steps
        if new == old:
            return None
        old = new
    raise AssertionError("too many strict steps")


def actual(x, f, k):
    visited = set()
    while x >> k:
        if x in visited:
            return None
        visited.add(x)
        x = f[x]
    return len(visited)


def exhaust(k, m):
    count = yes = 0
    mask = (1 << k) - 1
    for f in all_maps(k, m):
        def q(s, u):
            x = f[(u << k) | s]
            return x & mask, x >> k

        active = []
        for u in range(1, 1 << m):
            face = query_face(k, q, u)
            expected = {s: q(s, u)[1] for s in range(1 << k)
                        if q(s, u)[1].bit_count() == u.bit_count()}
            assert face == expected
            if u & (u - 1) == 0:
                active.append(face)
        for g in isometries(k):
            mapping = [g[z & mask] | (z & ~mask) for z in f]
            t = survival(k, m, g, active)
            times = [actual(x, mapping, k) for x in range(len(mapping))]
            assert (None in times) == (t is None)
            if t is not None:
                assert max(times) <= m * t
                assert max(z for x, z in enumerate(times) if (x >> k).bit_count() == 1) == t
                yes += 1
            count += 1
    print("dimensions", k, m, "maps", count, "attract", yes)


def adversary(k, hidden, order):
    # Two normal directions. For the first one either retain the hidden point
    # or omit it. The other one always returns to the face.
    mask = (1 << k) - 1
    n = 1 << (k + 2)
    f = []
    for x in range(n):
        s, u = x & mask, x >> k
        if u == 1:
            for j in order:
                if (hidden ^ s) >> j & 1:
                    s ^= 1 << j
                    break
        f.append(s)
    assert all(t <= mask for t in f)
    for retain in (False, True):
        if retain:
            f[hidden | (1 << k)] |= 1 << k
        for x in range(n):
            for j in range(k + 2):
                assert (f[x] ^ f[x ^ (1 << j)]).bit_count() <= 1
        assert any(actual(x, f, k) is None for x in range(n)) == retain


def main():
    assert __debug__
    for k, m in ((1, 1), (1, 2), (2, 1)):
        exhaust(k, m)
    count = 0
    for k in range(5):
        for hidden in range(1 << k):
            for order in permutations(range(k)):
                adversary(k, hidden, order)
                count += 1
    print("lower bound pairs", count)
    sharp = 0
    for k in range(1, 10):
        for m in range(1, 10, 2):
            if gcd(k, m) != 1:
                continue
            g = [((s << 1) & ((1 << k) - 1)) | (1 ^ (s >> (k - 1))) for s in range(1 << k)]
            faces = [{s: 1 << ((i + 1) % m) for s in range(1 << k)
                      if i < m - 1 or not s & 1} for i in range(m)]
            assert survival(k, m, g, faces) == (k + 1) * m
            sharp += 1
    print("sharp waiting times", sharp)


if __name__ == "__main__":
    main()
