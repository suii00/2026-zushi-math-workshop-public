"""Exhaustive checks for finding all periodic points by neighboring orbits."""
from collections import Counter


def neighbors(x, n):
    for i in range(n):
        yield x ^ (1 << i)


def periodic(f):
    # Directly take the eventual image of the entire cube.
    s = set(range(len(f)))
    while True:
        t = {f[x] for x in s}
        if t == s:
            return s
        s = t


def search(f, n, x):
    reads = {}

    def read(z):
        if z not in reads:
            reads[z] = f[z]
        return reads[z]

    known = set()
    while x not in known:
        known.add(x)
        x = read(x)
    while True:
        outside = {w for v in known for w in neighbors(v, n)}-known
        while True:
            subset = {read(w) for w in outside}-known
            assert subset <= outside
            if subset == outside:
                break
            outside = subset
        if not outside:
            return known, len(reads)
        known |= outside


def test(n):
    adj = [set(neighbors(x, n)) for x in range(1 << n)]
    f = []
    by_size = Counter()

    def enumerate_maps(x):
        if x == 1 << n:
            s = periodic(f)
            by_size[len(s)] += 1
            left = s.copy()
            while left:
                point = min(left)
                result, reads = search(f, n, point)
                assert result == s
                bound = n+1 if len(s) == 1 else (n-2)*len(s)+4
                assert reads <= bound
                while point in left:
                    left.remove(point)
                    point = f[point]
            return
        for value in range(1 << n):
            if all(value == f[y] or value in adj[f[y]] for y in adj[x] if y < x):
                f.append(value)
                enumerate_maps(x+1)
                f.pop()

    enumerate_maps(0)
    print("dimension", n, "maps", by_size.total())


if __name__ == "__main__":
    for dim in (1, 2, 3):
        test(dim)
    for dim in range(2, 17):
        ordered = [(1 << z.bit_count())-1 for z in range(1 << dim)]
        found, used = search(ordered, dim, 0)
        assert len(found) == dim+1 and used == (dim-2)*(dim+1)+4
    print("sorted chains through dimension", dim)
