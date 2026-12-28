"""Construct every allowed length and recompute all four invariants."""
from functools import cache
from itertools import combinations


def maximum(x, y, e, induced):
    if x == 0:
        return 2*e-1
    return 2*e + min(2*x-1 if induced else x, y, e+1)


def build(x, y, e, length, induced):
    g = []

    def connect(a, b):
        assert a != b
        g[a] |= 1 << b
        g[b] |= 1 << a

    def new():
        g.append(0)
        return len(g)-1

    def clique(k, known=()):
        nodes = list(known) + [new() for _ in range(k-len(known))]
        for a, b in combinations(nodes, 2):
            connect(a, b)
        return nodes

    def append_path(a, edges):
        for _ in range(edges):
            b = new()
            connect(a, b)
            a = b

    assert length <= maximum(x, y, e, induced)
    if x+e == 1:
        clique(x+2*y+2*e)
    elif length == 2:
        centre = new()
        clique(2+2*y, [centre])
        for _ in range(x):
            append_path(centre, 1)
        for _ in range(e-1):
            clique(3, [centre])
    elif length == 3 and e >= 2:
        centres = clique(e)
        clique(2+2*y, centres[:1])
        for a in centres[1:]:
            append_path(a, 1)
        for _ in range(x):
            append_path(centres[0], 1)
    elif length <= 2*e:
        assert length >= 4
        append_path(new(), length)
        clique(2+2*y, [length-1, length])
        if length % 2:
            e0, extra = (length+1)//2, x
        elif x:
            e0, extra = length//2, x-1
        else:
            e0, extra = length//2+1, 0
            append_path(2, 1)
        for _ in range(extra):
            append_path(1, 1)
        for _ in range(e-e0):
            append_path(length//2, 2)
    else:
        b = length-2*e
        assert 1 <= b <= min(2*x-1, y, e+1)
        count = min(b, e)
        pairs = max(0, b-x)
        assert 2*pairs <= b-1
        q = [new() for _ in range(count)]
        if b > e:
            connect(clique(3)[0], q[0])
        for i in range(count):
            cell = clique(3 + (2*(y-b) if i == 0 else 0))
            connect(q[i], cell[0])
            if i+1 < count:
                connect(cell[1], q[i+1])
            else:
                append_path(cell[1], 2*(e-count))
            remaining = count-i
            if remaining > 2*pairs:
                append_path(q[i], 1)
            elif remaining % 2 == 0:
                common = new()
                connect(q[i], common)
                connect(q[i+1], common)
                for a in cell[2:]:
                    connect(q[i], a)
        for _ in range(max(0, x-b)):
            append_path(q[0], 1)
    assert len(g) == x+2*y+2*e
    return g


def items(mask):
    while mask:
        a = mask & -mask
        yield a.bit_length()-1
        mask ^= a


def measure(g):
    full = (1 << len(g))-1

    @cache
    def numbers(mask):
        if mask == 0:
            return 0, 0
        i = min(items(mask), key=lambda j: (mask & g[j]).bit_count())
        smaller = mask ^ (1 << i)
        subset = smaller & g[i]
        if subset == smaller:
            return 1, mask.bit_count()//2
        a, v = numbers(smaller)
        a = max(a, 1+numbers(smaller ^ subset)[0])
        for j in items(subset):
            v = max(v, 1+numbers(smaller ^ (1 << j))[1])
        return a, v

    def eccentricity(i):
        seen = frontier = 1 << i
        k = 0
        while seen != full:
            more = 0
            for j in items(frontier):
                more |= g[j]
            frontier = more & ~seen
            assert frontier
            seen |= frontier
            k += 1
        return k

    def induced(i, allowed):
        return max((1+induced(j, allowed & ~g[i])
                    for j in items(allowed & g[i])), default=0)

    alpha, nu = numbers(full)
    numbers.cache_clear()
    diam = max(eccentricity(i) for i in range(len(g)))
    longest = max(induced(i, full ^ (1 << i)) for i in range(len(g)))
    return alpha, nu, diam, longest


def check(limit=27):
    triples = counts = paths = strict = 0
    for n in range(1, limit+1):
        for e in range(n//2+1):
            for y in range(n//2-e+1):
                x = n-2*e-2*y
                if e == 0 and x != 1:
                    continue
                triples += 1
                d = maximum(x, y, e, False)
                m = maximum(x, y, e, True)
                for k in range(min(n-1, 1 if x+e == 1 else 2), m+1):
                    g = build(x, y, e, k, k > d)
                    a, v, dist, length = measure(g)
                    assert (a, v, length) == (x+e, y+e, k)
                    assert dist <= d
                    if k <= d:
                        assert dist == k
                        counts += 1
                    else:
                        paths += 1
                        strict += dist < length
    assert paths == strict and strict > 0
    print('constructions', limit, triples, counts, paths)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    check()
