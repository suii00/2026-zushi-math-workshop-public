"""Check both colour choices and the extra first move on small connected boards."""
from collections import Counter
from functools import cache
from itertools import combinations


def check(a, b, counts):
    n = a + b
    edges = [(x, y) for x in range(a) for y in range(a, n)]
    for mask in range(1 << len(edges)):
        if mask.bit_count() < n-1:
            continue
        adj = [set() for _ in range(n)]
        for i, (x, y) in enumerate(edges):
            if mask >> i & 1:
                adj[x].add(y)
                adj[y].add(x)
        seen, todo = {0}, [0]
        while todo:
            fresh = adj[todo.pop()] - seen
            todo.extend(fresh)
            seen.update(fresh)
        if len(seen) < n:
            continue
        moves = [(1 << x | 1 << y, 1 << z) for y in range(n)
                 for x in adj[y] for z in adj[y] if x != z]

        @cache
        def value(p):
            return max((value(p ^ used ^ end) for used, end in moves
                        if p & used == used and not p & end), default=p.bit_count())

        f = max(value(((1 << n)-1) ^ (1 << i)) for i in range(n))
        value.cache_clear()
        counts["boards"] += 1
        for c in [range(a), range(a, n)]:
            k = len(c)
            # Hall deficiency, computed from all subsets.
            missing = max(t - len(set().union(*(adj[x] for x in s)))
                          for t in range(k+1) for s in combinations(c, t))
            gain = f - (n-2*k)
            assert 4*gain >= k-missing-1
            if not missing:
                counts["saturated"] += 1
                counts["sharp"] += gain == (k+2)//4
                if min(len(adj[x]) for x in c) >= 2:
                    assert 4*gain >= k+1
                    counts["extra"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    counts = Counter()
    for n in range(2, 8):
        for a in range(1, n//2+1):
            check(a, n-a, counts)
    print(dict(counts))
