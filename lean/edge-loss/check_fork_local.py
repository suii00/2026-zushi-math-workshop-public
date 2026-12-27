"""Worst loss for adding two leaves at one point. See ForkLocal.md."""
from functools import lru_cache
from itertools import permutations


def alpha(t, p, q):
    return max(t//2 + (p+1)//2 + (q+1)//2, (t+1)//2 + p//2 + q//2)


def bounds(t, p, q):
    """The old attachment is 0. Extra old points form a chain before 0."""
    n = t + p + q
    old, far = 1 << (n+1), 1 << (n+2)
    full = old - 2  # all new points, no old point
    neighbors = [set() for _ in range(n+3)]
    for i in range(1, n+3):
        j = t if i == t+p+1 else 0 if i == n+1 else i-1
        neighbors[i].add(j)
        neighbors[j].add(i)
    edges = [(1 << i) | (1 << j) for i, adj in enumerate(neighbors) for j in adj if i < j]
    jumps = [((1 << u) | (1 << v), 1 << w)
             for v, adj in enumerate(neighbors) for u, w in permutations(adj, 2)]

    @lru_cache(None)
    def solve(pegs, avoid, limit):
        # All endpoints of a jump must lie below 'limit'.
        if not any(pegs & edge == edge for edge in edges):
            return 1000 if pegs & avoid else 0
        return min((1 + solve(pegs ^ pair ^ end, avoid, limit)
                    for pair, end in jumps if end < limit and pegs & (pair | end) == pair),
                   default=1000)

    roots = neighbors[0] - {n+1}
    # Vacant, with no occupied old neighbor, with an occupied non-leaf,
    # or with an arbitrary occupied old neighbor.
    v0 = solve(full, 0, old)
    v1 = solve(full, 1, old)
    for r in roots:
        for j in neighbors[r] - {0}:
            v1 = min(v1, 2 + solve(full ^ (1 << j), 1, old),
                     3 + solve(full ^ (1 << j) ^ (1 << r), 1, old))
    v2 = solve(full | old, 1, far)
    # Occupied, using an old neighbor with (besides 0) no peg,
    # a non-leaf peg, precisely one peg, or >=2 pegs all on leaves.
    o0 = solve(full | 1, 0, far)
    o1 = solve(full | 1, old, far)
    for r in roots:
        o1 = min(o1, 2 + solve((full | 1) ^ (1 << r), 0, old),
                 3 + solve(full ^ (1 << r), 1, old))
    o2 = solve(full | 1 | far, 0, 2*far)
    o3 = solve(full | 1 | far, old, 2*far)
    # In the last case every old neighbor of 0 must be in this case,
    # so 0 is mandatory in the old graph.
    saving = alpha(t, p, q) - alpha(t-1, p, q) if t else int(p % 2 or q % 2)
    solve.cache_clear()
    loss = lambda cost: 5 * (cost + alpha(t, p, q) - n) - n
    return tuple(map(loss, (max(v0, v1), max(v0, v1, v2),
                            max(o0, o1), max(o0, o1, o2, o3-saving))))


def main():
    for fork, target, top in ((False, (5, 8, 13, 13), 24), (True, (9, 12, 11, 13), 20)):
        scores = []
        for n in range(2, top + 1):
            for t in (range(1, n-1) if fork else (0,)):
                for p in range(1, (n-t)//2 + 1):
                    q = n-t-p
                    scores.append(bounds(t, p, q))
                    if not fork and p+q > 2:
                        assert max(scores[-1][2:]) <= 7
        worst = tuple(map(max, zip(*scores)))
        assert worst == target
        print("fork" if fork else "pair", len(scores), worst)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()
