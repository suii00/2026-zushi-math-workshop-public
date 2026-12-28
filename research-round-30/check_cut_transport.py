"""A-price move-only distance: direct exclusion process vs signed cut minimization."""
from collections import Counter
from functools import cache
from heapq import heappop, heappush
from itertools import combinations, product
from math import inf


def direct(adj, w):
    """Transitions are the L and one-input rows, with no virtual vertices."""
    n = len(adj)
    arcs = {(0, v, 0) for v in adj[0]}
    for b, neighbors in enumerate(adj):
        for a in neighbors:
            for c in neighbors - {a}:
                arcs.add((a, c, w[b]))
                arcs.add((b, c, w[a]))
    for s in range(1 << n):
        best = {s: 0}
        heap = [(0, s)]
        while heap:
            cost, p = heappop(heap)
            if cost != best[p]:
                continue
            for i, j, length in arcs:
                if not (p >> i & 1) or p >> j & 1:
                    continue
                t = p ^ (1 << i) ^ (1 << j)
                if cost + length < best.get(t, inf):
                    best[t] = cost + length
                    heappush(heap, (cost + length, t))
        for t in range(1 << n):
            if t.bit_count() == s.bit_count():
                b = tuple((s >> i & 1) - (t >> i & 1) for i in range(n))
                yield b, best.get(t, inf)


def cut_formula(adj, par, order, w, next_w):
    """Construct signed cotree variables and minimize h by subtree DP."""
    n = len(adj)
    extra = []  # from, to, price +, price -, endpoint is a virtual center
    for u, neighbors in enumerate(adj):
        for v in neighbors - {par[u]}:
            if par[v] == u:
                continue
            extra.append((u, v, w[v]+w[u]-next_w[v], next_w[v]-w[u], True))
            if u < v:
                extra.append((u, v, min(w[i] for i in adj[u] - {v})+w[u]-w[v],
                              min(w[i] for i in adj[v] - {u})+w[v]-w[u], False))
        if u and neighbors - {par[u]}:
            length = min(w[i] for i in neighbors - {par[u]})
            if length < next_w[u]:
                extra.append((u, par[u], length+w[u]-w[par[u]], inf, False))
    assert all(min(a, b) >= 0 for _, _, a, b, _ in extra)

    @cache
    def options(q):
        # Cancel opposite flows. Combine equal residuals by minimum cost.
        out = {}
        opts = [range(-q if minus < inf else 0, q+1) for _, _, _, minus, _ in extra]
        for values in product(*opts):
            delta, into = [0]*n, [0]*n
            cost = 0
            for (u, v, plus, minus, center), z in zip(extra, values):
                delta[u] -= z
                delta[v] += z
                if center:
                    into[v] += z
                cost += z*plus if z >= 0 else -z*minus
            key = tuple(delta), tuple(into)
            out[key] = min(cost, out.get(key, inf))
        return sorted((a, d, i) for (d, i), a in out.items())

    def tree(b, delta, into, q):
        # At v, convert its table for k_v to costs for h_v and merge into the parent.
        sub = [a + d for a, d in zip(b, delta)]
        dp = [{e: 0} for e in into]
        for v in reversed(order[1:]):
            p = par[v]
            sub[p] += sub[v]
            tab = {}
            for h in range(-q, q+1):
                best = min((a + w[v]*max(k, 0) for k, a in dp[v].items()
                            if abs(k) <= q and 0 <= h+k-sub[v] <= q), default=inf)
                if best == inf:
                    continue
                best += w[p]*max(h, 0)
                for i, value in dp[p].items():
                    if abs(i+h) <= q:
                        tab[i+h] = min(tab.get(i+h, inf), value+best)
            dp[p] = tab
        assert sub[0] == 0
        return dp[0].get(0, inf)

    @cache
    def minimum(b):
        q = b.count(1)
        opt = inf
        for price, delta, into in options(q):
            if price >= opt:
                break
            opt = min(opt, price + tree(b, delta, into, q))
        return opt - sum(a*x for a, x in zip(b, w))

    return minimum


def audit(n, edges, stats):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    par, depth, order = [-1]*n, [0]*n, [0]
    for u in order:
        for v in sorted(adj[u]):
            if v and par[v] < 0:
                par[v] = u
                depth[v] = depth[u]+1
                order.append(v)
    if len(order) < n:
        return
    fib = [0, 1]
    for _ in range(n+1):
        fib.append(fib[-1]+fib[-2])
    w = [fib[d+1] for d in depth]
    next_w = [fib[d+2] for d in depth]
    minimum = cut_formula(adj, par, order, w, next_w)
    # Reachability in the downward DAG, including the extra arcs from depth one.
    reach = [{v} for v in range(n)]
    for v in reversed(order):
        for u in adj[v]:
            if depth[u] == depth[v]+1:
                reach[v].update(reach[u])
            if depth[u] == depth[v] == 1:
                for a in adj[u]:
                    if depth[a] == 2:
                        reach[v].update(reach[a])

    @cache
    def hall(b):
        sources = [i for i in range(n) if b[i] == 1]
        targets = {i for i in range(n) if b[i] == -1}
        for size in range(1, len(sources)+1):
            for group in combinations(sources, size):
                if len(targets.intersection(set.union(*(reach[i] for i in group)))) < size:
                    return False
        return True

    rank = len(edges)-n+1
    stats[n, rank, "boards"] += 1
    for b, value in direct(adj, w):
        assert minimum(b) == value, (edges, b, minimum(b), value)
        stats[n, rank, "pairs"] += 1
        stats[n, rank, "unreachable"] += value == inf
        star = n >= 2 and not rank and len(adj[0]) == n-1
        assert (value == inf) == (star and b[0] == -1)
        equal = value == -sum(a*x for a, x in zip(b, w))
        assert equal == hall(b)
        if not rank:
            sub = list(b)
            for v in reversed(order[1:]):
                sub[par[v]] += sub[v]
            assert equal == (max(sub) == 0)


def shapes(n):
    # Parenthesized unordered rooted trees; order the children lexicographically.
    levels = [["()"]]
    for size in range(2, n+1):
        candidates = sorted(s for level in levels for s in level)

        def fill(left, start):
            if not left:
                yield ""
                return
            for i in range(start, len(candidates)):
                a = candidates[i]
                if len(a) <= left:
                    for suffix in fill(left-len(a), i):
                        yield a+suffix

        levels.append(["("+s+")" for s in fill(2*(size-1), 0)])
    for shape in levels[-1]:
        path, edges = [], []
        for c in shape:
            if c == "(":
                if path:
                    edges.append((path[-1], len(edges)+1))
                path.append(len(edges))
            else:
                path.pop()
        yield edges


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    stats = Counter()
    for n in range(1, 8):
        for edges in shapes(n):
            audit(n, edges, stats)
    for n in range(3, 6):
        for edges in combinations(combinations(range(n), 2), n):
            audit(n, edges, stats)
    audit(4, [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)], stats)
    for n, r in sorted({(n, r) for n, r, _ in stats}):
        print(n, r, *(stats[n, r, k] for k in ["boards", "pairs", "unreachable"]))
