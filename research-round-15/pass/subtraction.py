"""Compute complete period witnesses for §4.2 of arXiv:2605.14321v1."""
from argparse import ArgumentParser
from functools import lru_cache


def mex(values):
    return next(g for g in range(len(values) + 1) if g not in values)


def families(n):
    return (
        ('a', (1, 2 * n, 2 * n + 1), 6 * n + 4),
        ('b', (1, 2 * n + 1, 2 * n + 3), 2 * n + 3),
        ('iii', (1, 2 * n + 1, 2 * n + 5), 2 * n + 5),
    )


def cycle(steps):
    """The last max(steps) pairs determine both subsequent values."""
    width = max(steps)
    plain, passed, seen = [], [], {}
    while True:
        x = len(plain)
        moves = [x - s for s in steps if s <= x]
        plain.append(mex({plain[y] for y in moves}))
        passed.append(mex({plain[x]} | {passed[y] for y in moves}) if moves else 0)
        if x + 1 < width:
            continue
        state = bytes(5 * p + q for p, q in zip(plain[-width:], passed[-width:]))
        first = seen.setdefault(state, x)
        if first != x:
            return plain, passed, first + 1 - width, x - first


def failure_points(steps, start, include_early):
    plain, passed, offset, period = cycle(steps)

    def get(row, x):
        return row[x if x < offset else offset + (x - offset) % period]

    # All shifted arguments used by the three tests are periodic past this point.
    stop = max(start, offset + max(steps)) + period
    reverse_plain, omit, reverse_pass = [], [], []
    for x in range(stop):
        g, h = get(plain, x), get(passed, x)
        if g != mex({get(plain, x + s) for s in steps}):
            reverse_plain.append(x)
        if h != mex({get(passed, x - s) for s in steps if s <= x}):
            omit.append(x)
        if h != mex({get(passed, x + s) for s in steps}):
            reverse_pass.append(x)
    # If x = a*k+1 is the threshold, y = k becomes eligible for a > 1.
    cutoff = start if include_early else start + 1
    relevant = [reverse_plain, [x for x in omit if x >= cutoff],
                [x for x in reverse_pass if x >= cutoff]]
    return offset, period, [xs[0] if xs else '-' for xs in relevant], max(passed)


def exact_moves(steps, x, allow_blocked_pass=False):
    """Second implementation evaluates the game tree directly."""
    @lru_cache(None)
    def value(y, unused):
        targets = tuple(y - s for s in steps if s <= y)
        can_pass = unused and y != 0 and (bool(targets) or allow_blocked_pass)
        if not targets and not can_pass:
            return 0
        results = [value(z, unused) for z in targets]
        if can_pass:
            results.append(value(y, False))
        return min(set(range(5)) - set(results))

    return value(x, False), tuple(value(x - d, True) for d in steps if d <= x), value(x, True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--max-n', type=int, default=200)
    args = parser.parse_args()
    totals = {}
    for n in range(1, args.max_n + 1):
        for name, steps, start in families(n):
            off, period, a1, mx = failure_points(steps, start, False)
            _, _, all_a, _ = failure_points(steps, start, True)
            category = (name, 'n≤2' if n <= 2 else 'n≥3', tuple(v != '-' for v in all_a), mx)
            totals[category] = totals.get(category, 0) + 1
            if n <= 5 or a1 != all_a:
                print(f'{name} n={n} S={steps} tail={off} period={period} '
                      f'first failures (35,36,37): a=1 {a1}, all scales {all_a}, max pass={mx}')
            if n <= 4 and a1[1] != '-':
                x = a1[1]
                g, moves, h = exact_moves(steps, x)
                assert mex(set(moves) | {g}) == h and mex(set(moves)) != h
                print(f'  direct x={x}: g(x)={g}, h successors={moves}, h(x)={h}' )
    print('Totals by family, parameter range, failing clauses at some scale, largest h:')
    for key, n in totals.items():
        print(key, n)
    print('Direct checks at x=a*k+1, a=2, n=3 under both terminal conventions:')
    for name, steps, k in families(3):
        scaled = tuple(2 * d for d in steps)
        x = 2 * k + 1
        for positive_pass in (False, True):
            g, left, h = exact_moves(scaled, x, positive_pass)
            right = tuple(exact_moves(scaled, x + s, positive_pass)[2] for s in scaled)
            print(f'{name}: {scaled=} {x=} {positive_pass=} {g=} {h=} '
                  f'past={left} {mex(set(left))=} future={right} {mex(set(right))=}')
    for name, steps, k in families(3):
        if name != 'a':
            for a in range(1, 5):
                assert exact_moves(tuple(a * s for s in steps), a * (k + 1))[2] == 1


if __name__ == '__main__':
    main()
