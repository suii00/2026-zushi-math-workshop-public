"""Check the restricted openings on two K4s joined by a path, independently."""

from functools import cache
from itertools import combinations


def solve(k):
    n = 8 + k
    adj = [set() for _ in range(n)]

    def edge(i, j):
        adj[i].add(j)
        adj[j].add(i)

    for part in (range(4), range(n - 4, n)):
        for i, j in combinations(part, 2):
            edge(i, j)
    for i in range(3, n - 4):
        edge(i, i + 1)

    @cache
    def independent(mask):
        if not mask:
            return 0
        b = mask & -mask
        t = mask ^ b
        near = sum(1 << j for j in adj[b.bit_length() - 1])
        return max(independent(t), 1 + independent(t & ~near))

    @cache
    def matching(mask):
        if not mask:
            return 0
        b = mask & -mask
        t = mask ^ b
        scores = [matching(t)]
        for j in adj[b.bit_length() - 1]:
            if t & (1 << j):
                scores.append(1 + matching(t ^ (1 << j)))
        return max(scores)

    jumps = []
    for i, nbr in enumerate(adj):
        for j in nbr:
            for h in adj[j] - {i}:
                jumps.append(((1 << i) | (1 << j), 1 << h))

    @cache
    def finish(mask):
        scores = []
        for pair, to in jumps:
            if mask & pair == pair and not mask & to:
                scores.append(finish(mask ^ pair ^ to))
        return max(scores) if scores else mask.bit_count()

    all_points = (1 << n) - 1
    alpha, nu = independent(all_points), matching(all_points)
    # The marked edges are 2--3 and (n-4)--(n-3).
    h = all_points ^ (3 << 2) ^ (3 << (n - 4))
    assert (n - alpha - nu, independent(h), matching(h)) == (2, alpha, n - 4 - alpha)
    holes = range(2, n - 2) if k <= 10 else (2, 3, 4, n - 5, n - 4, n - 3)
    f = max(finish(all_points ^ (1 << i)) for i in holes)
    assert 2 * f >= alpha + max(0, k // 2 - 4)
    return alpha, nu, f


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    for size in range(1, 13):
        print(size, *solve(size))
