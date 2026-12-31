"""Check every proposed local join by nonnegative linear combinations."""

from collections import Counter
from fractions import Fraction
from itertools import count

from check_thirds import verify


def combination(assumptions, goal):
    """Use a simplex dictionary to find coefficients. Check them separately."""
    n = len(goal)
    # Each variable is one of the original lengths or a nonnegative
    # linear form on them. All right-hand sides are zero.
    forms = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    forms.extend(assumptions)
    basic = list(range(n, len(forms)))
    free = list(range(n))
    rows = [list(map(Fraction, a)) for a in assumptions]
    rows.append([-Fraction(a) for a in goal])
    for steps in count():
        positive = [j for j in range(n) if rows[-1][j] > 0]
        if not positive:
            return steps, [(forms[free[j]], -cost) for j, cost in enumerate(rows[-1])
                           if cost]

        # Bland's tie rule. Substitute the leaving variable everywhere.
        j = min(positive, key=free.__getitem__)
        negative = [r for r in range(len(basic)) if rows[r][j] < 0]
        assert negative, "No implication"
        r = min(negative, key=basic.__getitem__)
        basic[r], free[j] = free[j], basic[r]
        scale = -rows[r][j]
        rows[r][j] = Fraction(-1)
        rows[r] = [z / scale for z in rows[r]]
        for t, row in enumerate(rows):
            if r == t or not row[j]:
                continue
            factor = row[j]
            row[j] = Fraction(0)
            rows[t] = [x + factor * y for x, y in zip(row, rows[r], strict=True)]


def check(assumptions, goal, stats):
    steps, terms = combination(assumptions, goal)
    total = [0] * len(goal)
    for form, multiplier in terms:
        assert multiplier >= 0
        assert form in assumptions or (min(form) >= 0 and sum(form) == 1)
        assert len(form) == len(goal)
        for j, value in enumerate(form):
            total[j] += multiplier * value
    assert tuple(total) == goal
    stats[steps] += 1


def side(n, i, k, j):
    assert 0 <= min(i, j) < k < max(i, j) <= n
    return tuple(7 * int(min(i, k) <= r < max(i, k))
                 - 3 * int(min(k, j) <= r < max(k, j)) for r in range(n))


def walk(node, assumptions, levels, stats):
    token = node[0]
    n = len(levels)
    if token == ".":
        def visit(t):
            if isinstance(t, int):
                assert 0 <= t < n
                return t, t + 1
            i, k = visit(t[0])
            m, j = visit(t[1])
            assert k == m
            check(assumptions, side(n, i, k, j), stats)
            check(assumptions, side(n, j, k, i), stats)
            return i, j

        assert visit(node[1]) == (0, n)
    elif isinstance(token, int):
        k = token
        assert 0 <= k < n
        assert Fraction(2 * 433, 7) * Fraction(3, 10) ** levels[k] > 1
        # Previous inequalities apply to the sum of the two new lengths.
        rows = [a[:k] + (a[k],) + a[k:] for a in assumptions]
        rows.extend((side(n + 1, k, k + 1, k + 2), side(n + 1, k + 2, k + 1, k)))
        walk(node[1], rows, levels[:k] + [levels[k] + 1] * 2 + levels[k + 1:], stats)
    else:
        row = side(n, *token)
        walk(node[1], assumptions + [row], levels, stats)
        walk(node[2], assumptions + [tuple(-x for x in row)], levels, stats)


def main():
    # The tree generator proposes a bracketing for each case. The proof
    # below does not need any assertion about its vertex or facet lists.
    stats = Counter()
    walk(verify(), [(-2, 5), (3, -7)], [0, 0], stats)
    print("valid local inequalities", sum(stats.values()),
          "pivots", sum(k * v for k, v in stats.items()), "maximum", max(stats))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
