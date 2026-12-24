"""Check the deep-position bound directly and via preparation."""
from functools import cache
from itertools import combinations

from check_general import events, prepare, sample


def exhaustive(n):
    all_edges = list(combinations(range(n), 2))
    count = cases = 0
    for bits in range(1 << len(all_edges)):
        adj = [set() for _ in range(n)]
        for i, (a, b) in enumerate(all_edges):
            if (bits >> i) & 1:
                adj[a].add(b)
                adj[b].add(a)
        depth = {0: 0}
        queue = [0]
        for a in queue:
            for b in adj[a] - depth.keys():
                depth[b] = depth[a] + 1
                queue.append(b)
        if len(queue) != n or max(depth.values()) < 3:
            continue
        count += 1
        jumps = [(1 << a | 1 << b, 1 << c)
                 for b in range(n) for a in adj[b] for c in adj[b] if c != a]

        @cache
        def score(p):
            return max((score(p ^ ab ^ c) for ab, c in jumps
                        if p & ab == ab and not p & c), default=p.bit_count())

        for t in range(2, max(depth.values())):
            for k in range(n):
                for independent in combinations(range(n), k):
                    if any(y in adj[x] for x, y in combinations(independent, 2)):
                        continue
                    M = set(independent)
                    initial = M | {x for x in queue if depth[x] > t}
                    outside = {x for x in queue if depth[x] >= t - 1} - M
                    best = score(sum(1 << x for x in initial))
                    assert best >= len(M) - len(outside)
                    prepare(adj, M, seed=bits, depth=depth, t=t)
                    cases += 1
    print(n, count, cases, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for size in (4, 5, 6):
        exhaustive(size)
    events.clear()
    for seed in range(1000):
        sample(seed, deep=True)
    print(dict(sorted(events.items())))
