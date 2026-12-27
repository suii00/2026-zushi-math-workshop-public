"""Small independent checks of the two successive neighborhood tests."""
from itertools import product
from recurrent_small import neighbors, periodic


def maps(n):
    ball = [set(neighbors(x, n)) | {x} for x in range(1 << n)]
    table = []

    def grow(x):
        if x == 1 << n:
            yield tuple(table)
            return
        for v in range(1 << n):
            if all(v in ball[table[y]] for y in ball[x] if y < x):
                table.append(v)
                yield from grow(x+1)
                table.pop()

    return grow(0)


def check(n, periods):
    points = tuple(range(1 << n))
    ball = [tuple(neighbors(x, n))+(x,) for x in points]
    total = passed = second = 0

    def image(f, a):
        return tuple(f[z] for z in a)

    for block in product(maps(n), repeat=periods):
        cycle = points
        for f in block:
            cycle = image(f, cycle)
        fixed_or_periodic = periodic(cycle)
        steps = block * (2*len(points))
        prefixes = [points]
        for f in steps:
            prefixes.append(image(f, prefixes[-1]))

        for x in fixed_or_periodic:
            total += 1
            first = None
            best = None
            for u, p in enumerate(prefixes):
                a = p[x]
                other = set(image(p, ball[x]))-{a}
                if len(other) > 1:
                    continue
                if first is None:
                    first = u
                    greedy = None
                if best is not None and u >= best:
                    break
                if not other:
                    end = u
                else:
                    b, = other
                    q = points
                    end = None
                    for t in range(u, len(prefixes)):
                        if q[a] == q[b] or len(set(image(q, ball[b]))) <= 2:
                            end = t
                            break
                        if t < len(steps):
                            q = image(steps[t], q)
                    if end is None:
                        continue
                if u == first:
                    greedy = end
                    second += end > u
                best = end if best is None else min(end, best)
            assert (best is not None) == (len(fixed_or_periodic) <= 2)
            if best is not None:
                assert best == greedy
                passed += 1

    print("dimension", n, "period", periods, "points", total,
          "certificates", passed, "second stage positive", second)


if __name__ == "__main__":
    check(2, 2)
    check(3, 1)
