"""Rooted graphs with at least four parallel paths and an interior entrance."""
from collections import Counter
from functools import cache
from itertools import product

from check_theta_small import audit, build, sequences
from check_unicyclic_small import solve_component


@cache
def nonempty_arms(n):
    if not n:
        return ((),)
    return tuple(
        (a,) + others
        for k in range(1, n + 1)
        for a in sequences(k)
        for others in nonempty_arms(n - k)
        if not others or a <= others[0]
    )


def codes(n):
    for i in range(1, n - 3):
        for j in range(1, n - i - 2):
            for k in range(1, n - i - j - 1):
                for bundle in nonempty_arms(n - i - j - k):
                    # There may be one direct edge in addition.
                    for arms in bundle, ((),) + bundle:
                        if len(arms) < 3:
                            continue
                        flip = tuple(sorted(a[::-1] for a in arms))
                        for x, left, right in product(sequences(i), sequences(j), sequences(k)):
                            if (left, right, arms) <= (right, left, flip):
                                yield x, left, right, *arms


def main():
    counts, paths, slack = Counter(), Counter(), 100
    for n in range(5, 10):
        for code in codes(n):
            n1, edges, p, blocks = build(code)
            assert n1 == n
            exact, _ = audit(n, edges, p, blocks)
            a, _, d, _ = solve_component(n, edges)
            assert a == exact and n >= 5 * d
            slack = min(slack, n - 5 * d)
            counts[n] += 1
            paths[len(code) - 2] += 1
    print("orders", *[counts[n] for n in range(5, 10)])
    print("paths", *[paths[k] for k in range(4, 9)])
    print("rooted", sum(counts.values()), "minimum_slack", slack)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
