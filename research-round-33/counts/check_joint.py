"""Exact rational checks for the two-parameter threshold in Joint.md."""
from fractions import Fraction as F


def constants(b):
    p = F(b, b - 1)
    q = F(b - 1, b - 2)
    r = F(b - 2, b - 3)
    return p, q, r


def lower(b, row, steps):
    """All logarithmic additions in the proof are multiplications here."""
    p = F(b, b - 1)
    q = F(b - 1, b - 2)
    if b >= 5:
        r = F(b - 2, b - 3)
        d, e, f = q / p, r / q, p**2 / q
    vals = [F(1)]
    qs = []

    def move(factor):
        x = vals[-1]
        assert 1 <= factor.numerator <= b and 1 <= factor.denominator <= b
        qs.append(factor.numerator * x)
        vals.append(x * factor)

    if row == 1:
        upper1, upper2 = p * q, p * q
        for _ in range(steps):
            move(q if vals[-1] < p else 1 / p)
    elif row == 2:
        upper1, upper2 = q * r / p, q * r
        for _ in range(steps):
            if vals[-1] < d:
                move(r)
                move(1 / q)
            else:
                move(p)
                move(1 / q)
            assert 1 <= vals[-1] < d * e
    else:
        assert row == 3 and b == 5
        s, h, t0 = f / d**2, d**2 / e, d * e / f
        assert 1 < h < t0 < s < d
        upper1, upper2 = p**2 * h, p**2 * q
        assert upper1 == F(128, 81) and upper2 == F(25, 12)

        def forward_d():
            move(q)
            move(1 / p)

        # The first value of the third construction is f, not one.
        vals[0] = f
        for _ in range(steps):
            x = vals[-1] / f
            assert 1 <= x < h
            move(q)
            move(1 / p)
            move(1 / p)
            assert vals[-1] == x
            forward_d()
            forward_d()
            while vals[-1] < f:
                move(q)
                move(1 / r)
                forward_d()
                forward_d()
            assert f <= vals[-1] < f * h
    assert max(vals) / min(vals) < upper1
    assert max(qs) / min(qs) < upper2
    end = vals[-1] / vals[0]
    bits = max(end.numerator, end.denominator).bit_length()
    return len(qs), bits


def all_values(b, u, v):
    """Exact union of feasible upper endpoints of the q interval, for each w."""
    assert 1 <= u <= v
    initial = (F(1), F(1), b * u)
    queue = [initial]
    seen = {initial[0]: [initial[1:]]}
    for x, lo, hi in queue:
        for j in range(1, b + 1):
            q = x * j
            left, right = max(lo, q), min(hi, q * v)
            if left > right:
                continue
            for k in range(1, b + 1):
                y = q / k
                if not 1 <= y <= u:
                    continue
                bands = seen.setdefault(y, [])
                if any(a <= left and right <= z for a, z in bands):
                    continue
                bands.append((left, right))
                queue.append((y, left, right))
                assert len(queue) <= 200000
    return len(seen), len(queue)


def main():
    for b in (3, 4, 5, 6, 8, 12):
        for row in range(1, 2 + (b >= 5) + (b == 5)):
            print("lower", b, row, *lower(b, row, 200))
    for b in (5, 6, 7, 8):
        p, q, r = constants(b)
        u = (p * q + q * r / p) / 2
        v = (p * q + q * r) / 2
        print("finite", b, u, v, *all_values(b, u, v))
    u, v = F(159, 100), F(41, 20)
    print("finite", 5, u, v, *all_values(5, u, v))


if __name__ == "__main__":
    main()
