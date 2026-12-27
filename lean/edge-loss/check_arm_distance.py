"""Local Pareto frontier and prices of paths. Python 3.12."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement

from check_exterior_price import Arm, fib, solve, inside, polygon, price, crossings
from check_price_transfer import exact


def candidates(n):
    """Triples (c,A,B) before removing redundant entries."""
    k = n//2
    if n == 1:
        return {(0, 0, 0)}
    if n == 2:
        return {(1, 0, 2), (1, 2, 0)}
    b = (n+1)//2
    rows = {(b, b-1, b+1), (k+1, k+1, k-1)}
    if n == 4:
        rows.add((2, 4, 2))
    if n % 2:
        y = 1+fib(2*k-2)
        rows.add((k, k+y, k+2*fib(2*k)-3*y))
    return rows


def compact(rows):
    return {x for x in rows
            if not any(y != x and all(p <= q for p, q in zip(y, x)) for y in rows)}


def predict(n, t, flag=False):
    k = n//2
    if n <= 2 or not t and not n % 2:
        return Q(k)
    if n % 2:
        return k+1-Q(1, min(1+fib(n-1), fib(t+3)))
    return k+Q(1, 4 if n == 4 or t == 1 and flag else 3)


def single():
    total = checks = 0
    for n in range(1, 17):
        edges = [(i, i+1) for i in range(n-1)]
        rows = tuple(sorted(Arm(n, edges).frontier()))
        assert compact(rows) == compact(candidates(n))
        total += len(rows)
        last = None
        for t in range(n+2):
            for flag in range(1+(t > 0)):
                z, a, w = solve(rows, t, flag)
                assert predict(n, t, flag) == z
                assert exact(n, edges, (0,), w-a/2, a/2) == z
                checks += 1
                if flag:
                    last = z
        if n >= 3 and n % 2:
            first = next(t for t in range(n+2) if predict(n, t) == last)
            assert first == n-3
            print("odd", n, "first", first, "cost", last)
    print("records", total, "maxima", checks)


def mixed():
    # Evaluate intersections for the restricted polygon in (a,w).
    # Compare with the unrestricted solver on sums of actual records.
    choices = {}
    small = {}
    for n in range(1, 10):
        choices[n] = Arm(n, [(i, i+1) for i in range(n-1)]).frontier()
        small[n] = candidates(n)
    count = 0
    for m, n in combinations_with_replacement(choices, 2):
        rows = tuple(sorted({tuple(p+q for p, q in zip(r, s))
                             for r in choices[m] for s in choices[n]}))
        for t, flag in ((0, 0), (1, 0), (1, 1), (2, 0), (3, 1), (9, 0)):
            poly = polygon(t, flag)+[(0, 1, 1), (1, 0, 1), (-2, 1, 0)]
            lines = set(poly)
            for b in (m, n):
                for c, a, h in small[b]:
                    for d, u, v in small[b]:
                        lines.add((h-a-v+u, 2*(a-c-u+d), 2*(d-c)))
            z = max(sum(min(price(r, *pt) for r in small[b]) for b in (m, n))
                    for pt in crossings(lines) if inside(pt, poly))
            assert z == solve(rows, t, flag)[0]
            count += 1
    print("mixtures", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    single()
    mixed()
