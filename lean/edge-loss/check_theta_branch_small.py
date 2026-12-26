"""Enumerate small instances of ThetaBranch.md, with repeated presentations."""

from itertools import combinations

from check_unicyclic_small import attach_tree, rooted_trees, solve_component


def check(n):
    total = tight = 0
    for h in range(3, n):
        d = n - h
        # Use every rooting of H (redundant), and root D at x = 0.
        for ts in rooted_trees(h):
            left = []
            assert attach_tree(ts, d, d + 1, left) == n
            for td in rooted_trees(d):
                edges = left.copy()
                assert attach_tree(td, 0, 1, edges) == d
                for p in range(d):
                    for size in range(3, h + 1):
                        for contacts in combinations(range(d, n), size):
                            graph = edges + [(p, j) for j in contacts]
                            _, _, excess, _ = solve_component(n, graph)
                            assert 5 * excess <= n
                            total += 1
                            tight += 5 * excess == n
    return total, tight


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for order in range(4, 9):
        print(order, *check(order))
