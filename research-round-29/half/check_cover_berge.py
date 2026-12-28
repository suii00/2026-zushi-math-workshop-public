"""Check the fixed-cover formula via vertex deletions, without generating matchings."""
from functools import cache
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
from check_rank_three_small import canonical


def connected(n_max):
    # Delete a leaf of a spanning tree to get a smaller connected graph.
    last = [()]
    for n in range(2, n_max + 1):
        seen = {}
        for edges in last:
            for k in range(1, n):
                for adj in combinations(range(n - 1), k):
                    ext = edges + tuple((i, n - 1) for i in adj)
                    seen[canonical(n, ext)] = ext
        last = tuple(seen.values())
        yield n, last


def verify(n, edges):
    v = frozenset(range(n))
    adj = {i: set() for i in v}
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)

    def subsets(s):
        for j in range(len(s) + 1):
            for u in combinations(s, j):
                yield frozenset(u)

    def parts(s):
        while s:
            p = {min(s)}
            while True:
                more = (set.union(*(adj[i] for i in p)) & s) - p
                if not more:
                    break
                p.update(more)
            yield frozenset(p)
            s -= p

    @cache
    def alpha(s):
        if not s:
            return 0
        i = min(s)
        return max(alpha(s - {i}), 1 + alpha(s - {i} - adj[i]))

    a = alpha(v)
    sets = [i for i in subsets(v) if len(i) == a == alpha(i)]
    r, tests = 0, 0
    for i in sets:
        c = v - i
        scores = {t: sum(len(q) % 2 for q in parts(c - t)) - len(t) for t in subsets(c)}
        d = max(scores.values())
        ri = a - d
        r = max(r, ri)
        for t, val in scores.items():
            if val != d:
                continue
            tests += 1
            qq = list(parts(c - t))
            assert len(t) + sum(alpha(q) - len(q) % 2 for q in qq) == ri - a + alpha(c - t)
            assert sum(alpha(q) for q in qq if len(q) % 2 == 0 or alpha(q) > 1) <= 2 * (ri - len(t))
    assert (r == 0) == ((n % 2 == 0 and a == 1) or (len(sets) == 2 and sets[0] == v - sets[1]))
    return 1, len(sets), tests, int(r == 0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for size, graphs in connected(7):
        print(size, *map(sum, zip(*(verify(size, g) for g in graphs))))
