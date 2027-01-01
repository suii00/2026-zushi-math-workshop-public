"""Independent formal series for Mixed.md. No game or C++ table data."""
from collections import Counter
from sys import argv, stdin


def candidates(n):
    """Necessary conditions only. τ=12 uses the equality classification."""
    for tau in range(12, n - 13):
        for nu in range(11, tau + 1):
            t = tau - nu
            if 7 * nu - 4 * t < 62 or (tau == 12 and t):
                continue
            for r in range(t + 1):
                u, c = n - 2 * nu - r, 2 * nu - tau
                lo = max(int(u > 0), 13 - c - r)
                hi = min(nu if u else 0, 2 * c - 12, c + r - int(t > 0))
                if u >= 0 and lo <= hi:
                    yield tau, nu, r


def count(n, cases, trimmed=False):
    def inventory(case):
        a, b, r = case[:3]
        return (case[3] if trimmed else n - 2 * b - r, r, a - b - r)

    targets = {inventory(case) for case in cases}
    possible = {(i, j, k) for u, r, p in targets for i in range(u + 1)
                for j in range(r + 1) for k in range(p + 1)}

    def mul(a, b):
        out = Counter()
        for (i, u, r, p), x in a.items():
            for (j, v, s, q), y in b.items():
                if i + j <= n and (u + v, r + s, p + q) in possible:
                    out[i + j, u + v, r + s, p + q] += x * y
        return out

    def seq(a):
        assert all(i > 0 for i, *_ in a)
        power = total = Counter({(0, 0, 0, 0): 1})
        while power:
            power = mul(power, a)
            total += power
        return total

    point = Counter({(1, 0, 0, 0): 1})
    square = Counter({(4, 0, 0, 0): 1})
    tree = Counter({(0, 1, 0, 0): 1})
    cycle = Counter({(0, 0, 1, 0): 1})
    pair = Counter({(0, 0, 0, 1): 1})
    prev = (Counter(),) * 11
    for _ in range(2 * n + 4):
        a, b, z, f, e, m, nn, bare, ready, c, rr = prev
        white_child = a + mul(cycle, m)
        extras = mul(cycle, e + nn) + mul(pair, ready) + mul(tree, rr)
        p0 = z + extras + mul(pair, bare)
        p1 = b + f + extras
        white, black, full = seq(p0), seq(p1), seq(p1 + white_child)
        no_flex = seq(b + extras)
        i = mul(point, white)
        v = mul(mul(i, p0), white)
        x = mul(point, no_flex)
        j = mul(point, black)
        y = mul(mul(j, white_child), full)
        h = mul(point, j)
        k = mul(mul(point, v) + mul(z, p1), black)
        next_a = mul(square + mul(point, x + y) + mul(h, k), white)
        next_b = mul(mul(point, v) + mul(z, white_child), full)
        next_z = mul(mul(point, i), full)
        next_f = mul(mul(point, i), no_flex)
        d = mul(point, full)
        ell = mul(i, d + e)
        next_e = mul(d, ell)
        next_m = mul(ell, d + e)
        next_n = mul(e, ell)
        next_bare = mul(j, j)
        next_ready = mul(j, y) + mul(y, j) + mul(y, y)
        roots = white_child + b + f + extras + mul(tree, c)
        g = mul(point, seq(roots))
        if trimmed:
            # c now records O, the completed pair with a white root.
            white_end = mul(point, seq(mul(tree, rr)))
            next_c = mul(white_end, g)
            next_r = mul(g, white_end)
        else:
            o = mul(g, c)
            next_c = mul(point, seq(o + mul(tree, rr)))
            next_r = mul(o, c)
        new = (next_a, next_b, next_z, next_f, next_e, next_m, next_n,
               next_bare, next_ready, next_c, next_r)
        if new == prev:
            return {case: roots[(n,) + inventory(case)] for case in cases}
        prev = new
    raise AssertionError("series did not stabilize")


def check(n, cases, lines, trimmed=False):
    expected = count(n, cases, trimmed)
    sums = Counter()
    for case in cases:
        first = next(lines)
        size, tau, nu, r, u, p, made, opened, roots, expressions, low, raw, shapes = map(int, first.split())
        assert size == n and (tau, nu, r) == case[:3]
        assert u == (case[3] if trimmed else n - 2 * nu - r)
        assert p == tau - nu - r
        assert expressions == expected[case] > 0
        assert made >= roots > 0 and 0 <= low <= roots <= expressions
        assert 0 <= shapes <= raw <= expressions and opened >= low
        part = 0
        total = []
        while True:
            if part:
                assert next(lines) == first
            *data, status = next(lines).split()
            assert status == "verified"
            j, pieces, done, calls, protected, endpoints, visits, depth = map(int, data)
            assert 0 <= j == part < pieces <= 1_000_000
            if part:
                assert pieces == parts
            parts = pieces
            assert done == (shapes + parts - 1 - part) // parts
            assert 0 <= done <= calls <= visits and 0 <= min(protected, endpoints)
            assert protected + endpoints <= calls - done
            assert 0 <= depth <= (n - 1) * (n - 2) // 2
            total.append((done, calls, visits, depth))
            part += 1
            if part == parts:
                break
        totals = [sum(values) for values in zip(*total)]
        assert totals[0] == shapes
        depth = max(row[-1] for row in total)
        print(*case, expressions, *totals[:3], depth)
        sums.update(expressions=expressions, shapes=shapes, calls=totals[1], visits=totals[2])
    assert not list(lines)
    print("total", len(cases), sums["expressions"], sums["shapes"], sums["calls"], sums["visits"])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions are required")
    if len(argv) == 7 and argv[1] == "trimmed":
        tau, nu, r, lo, hi = map(int, argv[2:])
        n = 2 * nu + r
        assert 23 <= n <= 29 and 11 <= nu <= tau <= 15 and 0 <= r <= tau - nu <= 3
        assert 0 <= lo <= hi <= nu
        cases = [(tau, nu, r, s) for s in range(lo, hi + 1)]
        check(n, cases, iter(stdin.read().splitlines()), trimmed=True)
        raise SystemExit
    if len(argv) not in (2, 3, 5) or argv[1] not in ("28", "29"):
        raise SystemExit("expected n [equal | odd | pairs | major | tau nu r]")
    n = int(argv[1])
    cases = list(candidates(n))
    if argv[2:] == ["equal"]:
        cases = [case for case in cases if case[0] == case[1]]
    elif argv[2:] == ["odd"]:
        cases = [(a, b, r) for a, b, r in cases if b >= 12 and a-b == r > 0]
    elif argv[2:] == ["pairs"]:
        cases = [(a, b, r) for a, b, r in cases if b >= 12 and a-b > r]
    elif argv[2:] == ["major"]:
        cases = [case for case in cases if case[1] >= 12]
    elif argv[2:]:
        case = tuple(map(int, argv[2:]))
        assert case in cases
        cases = [case]
    check(n, cases, iter(stdin.read().splitlines()))
