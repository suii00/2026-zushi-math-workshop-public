"""Exact fair-trajectory rank and ordered missing pairs in small cubes."""

from collections import Counter
from fractions import Fraction
from itertools import combinations

from gossip_bounds import check_schedule


def transition(n, calls):
    # Store the transpose so that a chronological call averages just two rows.
    rows = [[Fraction(i == j) for j in range(n)] for i in range(n)]
    for u, v in calls:
        rows[u] = rows[v] = [(a + b) / 2 for a, b in zip(rows[u], rows[v])]
    return list(zip(*rows))


def rank(matrix):
    rows = [list(row) for row in matrix]
    pivot = 0
    for col in range(len(rows[0])):
        r = next((i for i in range(pivot, len(rows)) if rows[i][col]), None)
        if r is None:
            continue
        rows[pivot], rows[r] = rows[r], rows[pivot]
        for i in range(pivot + 1, len(rows)):
            factor = rows[i][col] / rows[pivot][col]
            rows[i] = [x - factor * y for x, y in zip(rows[i], rows[pivot])]
        pivot += 1
    return pivot


def zeros_in_order(matrix, available):
    # In an ordered list starting at v, every later w has matrix[v][w] = 0.
    return max((1 + zeros_in_order(matrix, [w for w in available if not matrix[v][w]])
                for v in available), default=0)


def main():
    for k in (1, 2, 3):
        n = 1 << k
        calls = [(v, v ^ (1 << bit)) for bit in range(k) for v in range(n)
                 if v < v ^ (1 << bit)]
        assert set(sum((list(row) for row in transition(n, calls)), [])) == {Fraction(1, n)}
        check_schedule(range(n + 1), calls + [(n - 1, n)])
        maxima = Counter()
        checks = 0
        for count in range(3):
            for removed in combinations(range(len(calls)), count):
                retained = [e for t, e in enumerate(calls) if t not in removed]
                matrix = transition(n, retained)
                positive = sum(x > 0 for row in matrix for x in row)
                assert positive == check_schedule(range(n), retained)
                # Independently compare the support at every ordered pair.
                for source in range(n):
                    reached = {source}
                    for u, v in retained:
                        if u in reached or v in reached:
                            reached.update((u, v))
                    assert reached == {v for v in range(n) if matrix[source][v]}
                length = zeros_in_order(matrix, range(n))
                r = rank(matrix)
                assert length <= r <= count + 1
                maxima[count] = max(maxima[count], length)
                checks += 1
        print(f"Q{k}: {checks} deletion sets; largest ordered missing sets "
              f"by deletions {dict(maxima)}; pendant verified")
    star = [(0, 1), (0, 2), (0, 3)]
    assert check_schedule(range(4), star) == 13
    matrix = transition(4, star)
    assert rank(matrix) == zeros_in_order(matrix, range(4)) == 3
    print("Four-person three-call star: rank 3; ordered missing set size 3")


if __name__ == "__main__":
    main()
