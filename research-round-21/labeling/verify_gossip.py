"""Finite checks for the short paper. Run with CPython 3.12, without -O."""
from collections import defaultdict
from fractions import Fraction
from functools import cache


def upper(n):
    k = n.bit_length() - 1
    return Fraction(n * ((k - 1) * (1 << k) + n), 2 << k)


def split(n):
    width = 1
    while 2 * width * width < n:
        width *= 2
    a = ((n + width) // (2 * width)) * width
    b = n - a
    assert 0 < a < n and 0 < b < n and 16 * b <= 9 * n
    assert (n - 2 * a) ** 2 < 2 * n and a <= width * width
    assert upper(a).denominator == 1 and upper(a) + upper(b) >= upper(n) - Fraction(n, 2)
    return a, b


@cache
def count(n):
    u = upper(n)
    if u.denominator <= 2:
        return int(u)
    if n < 128:
        return sum(i.bit_count() for i in range(n))
    a, b = split(n)
    return count(a) + count(b) + min(a, b)


def cube(vertices):
    size = len(vertices)
    assert size and not size & (size - 1)
    for bit in range(size.bit_length() - 1):
        for i in range(size):
            j = i ^ (1 << bit)
            if i < j:
                yield vertices[i], vertices[j]


def exact(m, width, pools):
    # Split the last m - 2^k leaves of the complete tree at depth k.
    q = 1 << (m.bit_length() - 1)
    for shift in range(m):
        row = []
        label = shift
        for i in range(q):
            if i < 2 * q - m:
                team = [pools[label].pop() for _ in range(width // q)]
                label = (label + 1) % m
            else:
                left = [pools[label].pop() for _ in range(width // (2 * q))]
                label = (label + 1) % m
                right = [pools[label].pop() for _ in range(width // (2 * q))]
                label = (label + 1) % m
                yield from zip(left, right)
                team = left + right
            row.append(team)
        while len(row) > 1:
            for left, right in zip(row[::2], row[1::2]):
                yield from zip(left, right)
            row = [a + b for a, b in zip(row[::2], row[1::2])]
        assert len(row[0]) == width


def half(m, width, pools):
    h = m - width
    requests = defaultdict(list)
    teams = [[] for _ in range(m)]
    for j in range(m):
        edges = [(j + 2 * i) % m for i in range(h)]
        edges[-1] += edges[-1] % 2
        used = set()
        for a in edges:
            b = (a + 1) % m
            assert a not in used and b not in used
            used.update((a, b))
            requests[a].append(j)
        for a in range(m):
            if a not in used:
                teams[j].append(pools[a].pop())
    for a, slots in requests.items():
        if len(slots) % 2:
            assert a == 0
            teams[slots.pop()].append(pools[a].pop())
        while slots:
            u, v = pools[a].pop(), pools[(a + 1) % m].pop()
            yield u, v
            teams[slots.pop()].append(u)
            teams[slots.pop()].append(v)
    for team in teams:
        assert len(team) == width
        yield from cube(team)


def calls(n, start=0):
    width = n & -n
    m = n // width
    if m < 2 * width:
        pools = [list(range(start + i * width, start + (i + 1) * width)) for i in range(m)]
        for group in pools:
            yield from cube(group)
        yield from (exact if m <= width else half)(m, width, pools)
        assert not any(pools)
    elif n < 128:
        for bit in range(n.bit_length()):
            for i in range(n):
                j = i ^ (1 << bit)
                if i < j < n:
                    yield start + i, start + j
    else:
        a, b = split(n)
        yield from calls(a, start)
        yield from calls(b, start + a)
        for i in range(min(a, b)):
            yield start + i, start + a + i


def check(n):
    edges = list(calls(n))
    assert len(edges) == count(n)
    assert len({tuple(sorted(e)) for e in edges}) == len(edges)
    for order in (edges, reversed(edges)):
        knows = [1 << i for i in range(n)]
        sizes = [1] * n
        for a, b in order:
            assert 0 <= a < n and 0 <= b < n and not (knows[a] & knows[b])
            knows[a] = knows[b] = knows[a] | knows[b]
            sizes[a] = sizes[b] = sizes[a] + sizes[b]
            assert sizes[a] == knows[a].bit_count()
        missing = n * n - sum(sizes)
        if upper(n).denominator == 1:
            assert missing == 0
        if upper(n).denominator == 2:
            assert missing == (n & -n) ** 2


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    for n in range(1, 65537):
        u = upper(n)
        width = n & -n
        m = n // width
        assert (u.denominator == 1) == (m <= width)
        assert (u.denominator <= 2) == (m < 2 * width)
        assert 0 <= u - count(n) and (u - count(n)) ** 2 <= 9 * n
        if n >= 128:
            split(n)
    print("n = 1..65536: divisibility tests and squared error bound passed")
    sizes = list(range(1, 513)) + [513, 601, 1023, 1024, 1025, 1537, 2047, 3071]
    for n in sizes:
        check(n)
    print(len(sizes), "schedules verified in both orders")
    for n in (28, 40, 56, 72, 88, 144, 176):
        print("n =", n, "U =", upper(n), "edges =", count(n))


if __name__ == "__main__":
    main()
