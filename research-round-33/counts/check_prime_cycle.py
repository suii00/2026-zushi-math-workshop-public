"""Check complete finite orbits in the directed rings of PrimeCycle.md."""
from itertools import combinations
from math import gcd, isqrt, prod


def prime(k):
    return k >= 2 and all(k % d for d in range(2, isqrt(k) + 1))


def orbit(p, q):
    """Use enabling on all arcs, without restricting their order by hand."""
    n = len(p)
    assert all(1 < x < q < 2 * x for x in p)
    assert all(gcd(x, y) == 1 for x, y in combinations((*p, q), 2))
    sizes = [v for x in p for v in (x, q)]
    start = [v for x in p for v in (0, x - 1)]
    end = [v for x in p for v in ((-q) % x, x - 1 - ((-q) % x))]
    start[0] += q
    end[0] += q

    m = prod(p)
    period = m * n + sum(m * q // x for x in p)
    goal = [v for x in p for v in ((m - 1) * q // x, m - 1)]
    steps = sum(goal)
    assert 2 * n * (m - 1) <= steps <= 3 * n * (m - 1)
    assert steps < period
    z = [0] * (2 * n)
    board = start.copy()
    raw = bytearray()
    for tick in range(period):
        assert (board == start) == (tick == 0)
        assert (board == end) == (tick == steps)
        if tick == steps:
            assert z == goal
        (arc,) = (e for e, r in enumerate(sizes) if board[e] >= r)
        nxt = (arc + 1) % (2 * n)
        board[arc] -= sizes[arc]
        board[nxt] += sizes[arc]
        assert board[nxt] <= 2 * q
        z[arc] += 1
        raw.append(arc % 2)
    assert board == start
    assert z == [v for x in p for v in (m * q // x, m)]
    h = 6 * n * q + 3
    data = bytes(raw) * (2 + h // period)
    assert len({data[j:j + h] for j in range(period)}) == period
    return period, steps, h


def main():
    tests = [(p, q) for n in (2, 3)
             for *p, q in combinations(range(2, 20), n + 1)
             if q < 2 * p[0]
             and all(gcd(x, y) == 1 for x, y in combinations((*p, q), 2))]
    rows = [orbit(p, q) for p, q in tests]
    print(f"orbits={len(rows)} steps={sum(row[0] for row in rows)}")
    print(f"largest (period, first_hit, window)={max(rows)}")
    n = 128
    block = [x for x in range(n**3, n**3 + n**2) if prime(x)]
    assert len(block) > n and block[n] * n <= block[0] * (n + 1)
    print(f"n={n} p1={block[0]} pn={block[n - 1]} Q={block[n]}")


if __name__ == "__main__":
    main()
