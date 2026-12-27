"""Intersections of optimizers, and direct tests of local path costs."""
from functools import lru_cache
from itertools import combinations
import sys

from check_fork_local_small import graph, play


def compare(v, edges, lengths):
    segments = []
    n = v
    links = []
    for (a, b), size in zip(edges, lengths):
        path = [a, *range(n, n+size), b]
        n += size
        links.extend(zip(path, path[1:]))
        segments.append(path)
    assert len({tuple(sorted(e)) for e in links}) == len(links)
    adj = graph(n, links)
    masks = [sum(1 << j for j in row) for row in adj]

    @lru_cache(None)
    def solve(subset):
        if not subset:
            return 0, 0
        i = (subset & -subset).bit_length()-1
        alpha0, same0 = solve(subset ^ (1 << i))
        alpha1, same1 = solve(subset & ~(masks[i] | (1 << i)))
        alpha1 += 1
        same1 |= 1 << i
        if alpha1 > alpha0:
            return alpha1, same1
        if alpha0 > alpha1:
            return alpha0, same0
        return alpha0, same0 & same1

    choices = [(s, s.bit_count()) for s in range(1 << v)]
    # Each segment is split at the omitted interior vertices.
    @lru_cache(None)
    def penalty(i, removed):
        path = segments[i]
        points = [0, *(j for j, x in enumerate(path[1:-1], 1) if x in removed),
                  len(path)-1]
        parts = [(path[l], path[r], r-l-1) for l, r in zip(points, points[1:])]
        return [sum((length+1)//2 - ((s >> a & 1) + (s >> b & 1) + length % 2 >= 2)
                    for a, b, length in parts) for s, _ in choices]

    count = 0
    for k in range(3):
        for omit in combinations(range(n), k):
            forbid = sum(1 << j for j in omit)
            values = [size for _, size in choices]
            for i, path in enumerate(segments):
                scores = penalty(i, tuple(x for x in omit if x in path[1:-1]))
                values = [a+b for a, b in zip(values, scores)]
            highest = max(val for s, val in enumerate(values) if not s & forbid)
            common = (1 << v)-1
            for s, val in enumerate(values):
                if not s & forbid and val == highest:
                    common &= s
            exact, forced = solve(((1 << n)-1) ^ forbid)
            assert (highest, common) == (exact, forced & ((1 << v)-1))
            count += 1
    solve.cache_clear()
    penalty.cache_clear()
    return count


def profiles():
    records = samples = count = 0
    for row in sys.stdin:
        _, v, _, _, flags, *codes = map(int, row.split())
        edges = [divmod(code, 10) for code in codes]
        records += 1
        for pattern in (0, (1 << len(edges))-1, 0b1010101010):
            lengths = []
            for j, (a, b) in enumerate(edges):
                size = pattern >> j & 1
                if a == b or (not size and (flags >> j & 1 or (a, b) in edges[:j])):
                    size += 2
                lengths.append(size)
            count += compare(v, edges, lengths)
            samples += 1
    assert records == 85
    print("profiles", records, samples, count)


def cost(length, empty):
    if empty:
        return 0 if length == 1 else 1 if length <= 3 else 2
    return 2 if length == 1 else 1 if length == 2 else 2 + length % 2


def paths():
    tests = 0
    for n in (3, 4):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            old = graph(n, [e for i, e in enumerate(pairs) if mask >> i & 1])
            if min(map(len, old)) < 2:
                continue
            for i, j in combinations(range(n), 2):
                for l in range(1, 7):
                    for r in range(1, 7):
                        adj = [a.copy() for a in old]
                        for site, length in ((i, l), (j, r)):
                            for _ in range(length):
                                adj[site].add(len(adj))
                                adj.append({site})
                                site = len(adj)-1
                        for s in range(1 << n):
                            pegs = {v for v in range(n) if s >> v & 1}
                            if any(old[v] & pegs for v in pegs):
                                continue
                            h = play(adj, pegs | set(range(n, n+l+r)))
                            extra = h - l//2 - r//2
                            assert extra <= min(cost(l, i not in pegs) + cost(r, False),
                                                cost(l, False) + cost(r, j not in pegs))
                            loss = 5*extra-l-r
                            if i not in pegs and j not in pegs:
                                assert loss <= 12
                            if any(old[z] & pegs == {a} for a in (i, j) for z in old[a]):
                                assert loss <= 16
                            tests += 1
    print("paths", tests)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    profiles()
    paths()
