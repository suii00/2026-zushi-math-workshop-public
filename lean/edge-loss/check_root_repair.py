"""Independent ordinary-jump searches for RootRepair.md."""

from collections import Counter, deque
from functools import cache
from itertools import product

from check_rank_three_small import graphs


def jumps(adj, start, q):
    # Repair by ordinary jumps, ending with q empty.
    seen = {start}
    todo = deque([(start, 0)])
    while todo:
        s, d = todo.popleft()
        if q not in s and all(not adj[a] & s for a in s):
            return d
        for a in s:
            for b in adj[a] & s:
                for c in adj[b]-s:
                    t = s ^ {a, b, c}
                    if t not in seen:
                        seen.add(t)
                        todo.append((t, d+1))
    raise AssertionError("no repair")


def sharp(r, k, m=None):
    # m of the r marked vertices have k outgoing conflicts, the rest one.
    if m is None:
        m = r
    q, t = 0, 1
    adj = [set() for _ in range(2+r+3*(m*k+r-m))]
    start = set()

    def edge(a, b):
        adj[a].add(b)
        adj[b].add(a)

    for i in range(r):
        y = 2+i
        edge(q, y)
        start.add(y)
        for j in range(k if i < m else 1):
            b = 2+r+3*(min(i, m)*(k-1)+i+j)
            start.update((b, b+2))
            edge(y, b)
            edge(b, b+1)
            edge(b+1, b+2)
            if j == 0:
                edge(b+2, t)
    return jumps(adj, frozenset(start), q)


def repair():
    count, tight = Counter(), Counter()
    for n, edges in graphs(6):
        adj = [set() for _ in range(n)]
        for a, b in edges:
            adj[a].add(b)
            adj[b].add(a)

        @cache
        def best(occ, marks):
            larger = [row | ({n} if v in marks else set()) for v, row in enumerate(adj)]
            return jumps(larger+[set(marks)], occ, n)

        for mask in range(1 << n):
            occ = frozenset(i for i in range(n) if mask >> i & 1)
            active = [(a, b) for a, b in edges if a in occ and b in occ]
            if not active:
                continue
            for bits in product((0, 1), repeat=len(active)):
                directed = [(b, a) if flip else (a, b)
                            for (a, b), flip in zip(active, bits)]
                if any(len(adj[b]) < 2 for a, b in directed):
                    continue
                tails = Counter(a for a, b in directed)
                r, m = len(tails), sum(x > 1 for x in tails.values())
                # All other vertices may optionally be adjacent to q. The
                # same repair ending with q empty also works in that case.
                moves = best(occ, frozenset(tails))
                limit = r + ((2*m-r+2)//3 if 2*m > r else r % 2)
                assert moves <= limit
                count[r, m] += 1
                if moves == limit:
                    tight[r, m] += 1
    print("repairs", count.total(), "one exception", sum(
        v for (r, m), v in count.items() if m <= 1), "tight", tight.total())
    values = [sharp(r, 1) for r in range(1, 7)]
    assert values == [2, 2, 4, 4, 6, 6] and sharp(2, 2) == 3
    multi = [sharp(r, 2) for r in range(1, 6)]
    assert multi == [2, 3, 4, 6, 7]
    print("sharp", values, "two branches each", multi)
    for r in range(1, 4):
        values = [sharp(r, 2*r, m) for m in range(r+1)]
        assert values == [max(r+r % 2, (2*r+2*m+2)//3) for m in range(r+1)]
        print("mixed", r, values)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    repair()
