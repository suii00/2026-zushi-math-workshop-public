"""Raw toggles vs. alternating signs. Use Python 3.12 without optimization."""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from check_budget import graphs, rules


def evaluate(n, edges, x, marks, direct):
    # None selects words with no special root. The direct implementation
    # runs backwards in the full configuration space, starting at all
    # independent sets. The other implementation erases columns first.
    full = (1 << n)-1
    live = full if direct else full ^ marks
    moves = {(a & live, b & live, int(c != "C"))
             for a, b, c in rules(n, edges, x or 0) if x is not None or c == "O"}
    conflicts = [(1 << i | 1 << j) for i, j in edges]

    def clean(s):
        return all((s & e) != e for e in conflicts)

    if direct:
        for i in range(n):
            if marks >> i & 1:
                moves.update(((0, 1 << i, 0), (1 << i, 0, 0)))
        moves = {(b, a, cost) for a, b, cost in moves}
        start = [s for s in range(1 << n) if clean(s)]
    else:
        start = [live]
    queue = deque(start)
    dist = dict.fromkeys(start, 0)
    while queue:
        s = queue.popleft()
        if (s == full if direct else clean(s)):
            return dist[s]
        for a, b, cost in moves:
            if s & (a | b) != a:
                continue
            z = s ^ a ^ b
            if dist[s]+cost < dist.get(z, 10**6):
                dist[z] = dist[s]+cost
                (queue.append if cost else queue.appendleft)(z)
    return None


def cover(n, edges):
    return min(s.bit_count() for s in range(1 << n)
               if all(s & (1 << i | 1 << j) for i, j in edges))


def masks(n, k):
    for t in combinations(range(n), k):
        yield sum(1 << v for v in t)


def profile(n, edges, x):
    return [min(evaluate(n, edges, x, s, False) for s in masks(n, k))
            for k in range(cover(n, edges)+1)]


def main():
    stats = Counter()
    values = Counter()
    for n, edges in graphs(7):
        stats["graphs"] += 1
        tau = cover(n, edges)
        for x in range(n):
            stats["roots"] += 1
            m = evaluate(n, edges, x, 0, False)
            if m > tau:
                p = profile(n, edges, x)
                assert p[-1] == 0
                # First density at which the lower convex envelope hits tau.
                threshold = min(Fraction(i*(tau-b)+j*(a-tau), n*(a-b))
                                for i, a in enumerate(p) for j, b in enumerate(p)
                                if a > tau >= b)
                values[n, tau, tuple(p), threshold] += 1
            if n > 5:
                continue
            for s in range(1 << n):
                rooted = evaluate(n, edges, x, s, False)
                assert rooted == evaluate(n, edges, x, s, True)
                assert rooted == 0 if s.bit_count() == n else rooted <= m
                stats["rooted"] += 1
                if x == 0:
                    length = evaluate(n, edges, None, s, False)
                    assert length == evaluate(n, edges, None, s, True)
                    stats["words"] += 1
                for i, j in edges:
                    if i != x and j != x:
                        continue
                    both = s | (1 << i) | (1 << j)
                    assert evaluate(n, edges, None, both, False) <= rooted
                    stats["simulate"] += 1

    square = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 1)]
    print("square", profile(5, square, 0))
    assert profile(5, square, 0) == [3, 1, 0]
    print(sorted(stats.items()))
    for key, count in sorted(values.items()):
        print(*key, count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()
