"""Check the layer construction directly on small labelled graphs."""
from collections import Counter, deque
from functools import cache
from itertools import combinations, permutations


def metrics(adj, subset, x):
    distance = {x: 0}
    order = [x]
    for a in order:
        for b in adj[a] & subset:
            if b not in distance:
                distance[b] = distance[a]+1
                order.append(b)
    return distance


def components(adj, subset):
    pool = set(subset)
    while pool:
        found = frozenset(metrics(adj, pool, min(pool)))
        pool.difference_update(found)
        yield found


def independent(adj, subset):
    return not any(adj[a] & subset for a in subset)


@cache
def solve(adj, block, x):
    moves = [(a, b, c) for b in block for a, c in permutations(adj[b] & block, 2)]
    # Legal transitions. The tuple of changed points records the entire operation.
    def steps(p):
        for a, b, c in moves:
            if a in p and b in p and c not in p:
                yield p ^ {a, b, c}, ("J", a, b, c)
        if x not in p:
            yield p | {x}, ("C", x)
        else:
            yield p - {x}, ("D", x)
            for y in adj[x] & block:
                yield p ^ {x, y}, ("U" if y in p else "L", x, y)

    queue = deque([block])
    cost, path = {block: 0}, {block: ()}
    while queue:
        p = queue.popleft()
        for q, step in steps(p):
            free = step[0] == "C"
            nxt = cost[p] + int(not free)
            if q in cost and cost[q] <= nxt:
                continue
            cost[q], path[q] = nxt, path[p] + (step,)
            (queue.appendleft if free else queue.append)(q)
    vertices = list(block)
    ends = [frozenset(s) for j in range(len(block)+1)
            for s in combinations(vertices, j) if independent(adj, set(s))]
    best = min((s for s in ends if s in cost), key=lambda s: (cost[s], len(s)))
    alpha = max(map(len, ends))
    return alpha, cost[best], best, path[best]


def check(adj, root, stats):
    full = frozenset(range(len(adj)))
    dist = metrics(adj, full, root)
    if len(dist) < len(full):
        return
    stats["roots"] += 1
    phi = (1+5**0.5)/2
    for i in range(max(dist.values())+1):
        layer = {x for x in full if dist[x] == i}
        blocks = {x: {x} for x in layer}
        for comp in components(adj, {x for x in full if dist[x] > i}):
            contacts = [x for x in layer if adj[x] & comp]
            blocks[min(contacts)].update(comp)
            stats["multiple"] += len(contacts) > 1
        result = set()
        stats["cuts"] += 1
        for x, block in blocks.items():
            alpha, m, end, path = solve(adj, frozenset(block), x)
            d = m + alpha - len(block)
            count = Counter(t[0] for t in path)
            c, u, l = (count[k] for k in "CUL")
            weight = sum(phi**(i-dist[a]) for a in block)
            assert len(end) == alpha - d + c - u + l
            assert c <= 2*m and m <= len(block)
            assert phi*u <= weight + c + 1e-10
            assert len(end) >= alpha - d - weight/phi - 1e-10
            result.update(end - {x})
            stats["blocks"] += 1
            stats["outward"] += u > c
        assert independent(adj, result)
        assert all(dist[x] > i for x in result)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    totals = Counter()
    for n in range(1, 6):
        possible = list(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            G = [set() for _ in range(n)]
            for j, (a, b) in enumerate(possible):
                if mask >> j & 1:
                    G[a].add(b)
                    G[b].add(a)
            for root in range(n):
                check(tuple(map(frozenset, G)), root, totals)
            solve.cache_clear()
    print(*(f"{key}={totals[key]}" for key in
            ("roots", "cuts", "blocks", "multiple", "outward")))
