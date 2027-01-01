"""短い語、格子の二段の丸め、反復の代表出現を整数算術で検査する。"""

from bisect import bisect_right

Q = 9


def power(x):
    return 1 << (x - 1).bit_length()


def grid(n, h, edge):
    cuts = [0]
    stack = [n]
    while stack:
        p = stack.pop()
        if p == 1 or p * h <= n:
            assert p * Q * h > n
            cuts.append(cuts[-1] + p)
        else:
            left = (p + Q - 1) // Q if edge else p // 2
            assert 0 < left <= p - left <= 8 * left
            stack.extend([p - left, left])
    assert cuts[-1] == n
    return cuts


def rounded(cuts, a, u):
    n = cuts[-1]
    assert u <= a <= 2 * Q * u and u * a <= n
    idx = [bisect_right(cuts, n * i // a) - 1 for i in range(a + 1)]
    assert idx[0] == 0 and idx[-1] == len(cuts) - 1
    for i, j in zip(idx, idx[1:]):
        assert i < j and u * abs(a * (cuts[j] - cuts[i]) - n) <= n
    return idx


def atom(parts, u, h, edge):
    e, total = min(parts), sum(parts)
    if e < 4 * u * u:
        pending = [total]
        while pending:
            p = pending.pop()
            if p > 4 * u * u:
                pending.extend([p // 2, (p + 1) // 2])
            else:
                assert p == total or 2 * u * u <= p
        return 1, 0, 0
    m = power((u * total + e - 1) // e)
    assert m * e < 2 * u * total <= 2 * m * e
    counts = [p * m // total for p in parts]
    to_raise = m - sum(counts)
    for i, p in enumerate(parts):
        if to_raise and p * m % total:
            counts[i] += 1
            to_raise -= 1
    assert sum(counts) == m
    level = []
    for i, (p, a) in enumerate(zip(parts, counts)):
        assert abs(p * m - total * a) < total
        cuts = grid(p, h, edge)
        idx = rounded(cuts, a, u)
        for left, right in zip(idx, idx[1:]):
            length = cuts[right] - cuts[left]
            assert u * abs(m * length - total) <= 2 * total
            level.append((length, i, i))
    created = 0
    while len(level) > 1:
        up = []
        cross = 0
        for (x, i, j), (y, r, s) in zip(level[::2], level[1::2]):
            assert u * abs(x - y) <= 2 * (x + y)
            assert j <= r <= j + 1
            cross += i < s
            up.append((x + y, i, s))
        assert cross <= len(parts) - 1
        created += cross
        level = up
    assert level[0][0] == total
    return 0, 1, created


def test_atoms():
    short = large = cross = 0
    for u in (6, 8):
        h = 2 * Q * u * u
        for edge in (False, True):
            for n in (2*u*u, 4*u*u, 8*u**3, 8*Q*h*u*u, 2**50+17):
                cuts = grid(n, h, edge)
                for a in range(u, min(2*Q*u, n//u) + 1):
                    ids = rounded(cuts, a, u)
                    if a not in (u, 2*u, 2*Q*u):
                        continue
                    for b in (0, a//2, a-1):
                        i, j = ids[b:b+2]
                        pieces = [cuts[k+1] - cuts[k] for k in range(i, j)]
                        v, w, z = atom(pieces, u, h, edge)
                        short += v
                        large += w
                        cross += z
    return short, large, cross


def test_powers():
    examples = reps = exponents = 0
    for u in (6, 8):
        h = 2 * Q * u * u
        d = power(2 * Q * h * h)
        for k in (d, d+1, 2*d-1, d*d+17):
            saved = {}
            for depth in range(d.bit_length()):
                step = d >> depth
                for start in sorted({0, d-step, ((d-step)//2//step)*step}):
                    origin = start * k // d
                    n = (start+step) * k // d - origin
                    if n * Q * h < k:
                        continue
                    examples += 1
                    assert (k+d-1)//d * h <= n
                    if n in saved:
                        continue
                    saved[n] = start
                    reps += 1
                    cuts, cells = [0], [start]
                    stack = [(start, start+step)]
                    while stack:
                        i, j = stack.pop()
                        if (j*k//d - i*k//d)*h <= n:
                            cuts.append(j*k//d - origin)
                            cells.append(j)
                        else:
                            assert j > i+1
                            mid = (i+j)//2
                            stack.extend([(mid, j), (i, mid)])
                    assert cuts[-1] == n
                    for a in (u, 2*u, 2*Q*u):
                        if u*a > n:
                            continue
                        ids = rounded(cuts, a, u)
                        for i, j in zip(ids, ids[1:]):
                            q = cells[j] - cells[i]
                            x = cuts[j] - cuts[i]
                            assert 0 <= x-q*(k//d) <= q
                            assert x in (q*k//d, (q*k+d-1)//d)
                            exponents += 1
            assert len(saved) <= 2 * d.bit_length()
    return examples, reps, exponents


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print("atoms", *test_atoms())
    print("powers", *test_powers())
