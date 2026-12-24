"""Audit the four starts in BranchHeight.md. Python 3.12 standard library."""
from collections import Counter
from itertools import combinations_with_replacement, permutations
from random import Random


def board(t, m, edges):
    c, a = set(range(t)), set(range(t, t + m))
    adj = {i: set() for i in c | a}
    for i, j in edges:
        assert i in c and j in a
        adj[i].add(j)
        adj[j].add(i)
    return c, a, adj


def small():
    for t in range(1, 5):
        for m in range(t, 10 - t):
            for ns in combinations_with_replacement(range(1, 1 << t), m):
                if any(sum(bool(b & v) for v in ns) < b.bit_count()
                       for b in range(1, 1 << t)):
                    continue
                c, a, adj = board(t, m, [(i, t + j) for j, v in enumerate(ns)
                                       for i in range(t) if v >> i & 1])
                bfs = [0]
                for i in bfs:
                    bfs.extend(sorted(adj[i].difference(bfs)))
                if len(bfs) != t + m:
                    continue
                partners = next(p for p in permutations(sorted(a), t)
                                if all(p[i] in adj[i] for i in c))
                yield c, a, adj, partners


def larger(seed):
    rng = Random(seed)
    t = rng.randrange(10, 31)
    # Build a tree by adding each matched pair at a previous point.
    edges = [(i, t+i) for i in range(t)]
    for i in range(1, t):
        j = rng.randrange(i)
        edges.append((j, t+i) if rng.randrange(2) else (i, t+j))
    for i in range(rng.randrange(t+1)):
        edges.append((rng.randrange(t), t+rng.randrange(t)))
    return *board(t, t, edges), tuple(range(t, t*2))


def audit(c, a, adj, partners, counts):
    all_v = c | a
    tree = {v: set() for v in all_v}
    order = [0]
    for x in order:
        for y in sorted(adj[x].difference(order)):
            tree[x].add(y)
            order.append(y)
    assert set(order) == all_v
    longest = {}
    for v in reversed(order):
        tree[v] = {x for x in tree[v] if x in longest}
        if v in c or tree[v]:
            longest[v] = (v,) + max((longest[x] for x in tree[v]), key=len, default=())

    gap = 1

    def begin(v):
        hole.clear()
        hole.add(v)

    def jump(x, y, z):
        assert x != z and {x, z} <= adj[y]
        assert x not in hole and y not in hole and z in hole
        hole.remove(z)
        hole.update((x, y))
        counts["jumps"] += 1

    def witness(target):
        nonlocal gap
        dead = {x for x in c - hole if adj[x] <= hole}
        value = len(c & hole) + len(dead) - len(a & hole)
        assert value >= target
        gap = max(gap, value)

    hole = set()
    sums = []
    for v in longest:
        paths = sorted([longest[x] for x in tree[v]], key=len, reverse=True)
        sums.append(sum(map(len, paths)))
        d = len(paths)
        heights = [len(c.intersection(path)) for path in paths]
        if not d:
            continue
        if v in a:
            # The common-neighbour lower bound on d selected neighbours.
            if d >= 2:
                arms = sorted(tree[v], key=lambda x: (partners[x] == v, x))
                if d % 3 == 2:
                    start = arms.pop()
                    begin(arms[0])
                    jump(start, v, arms[0])
                else:
                    begin(v)
                while len(arms) >= 3:
                    x, z, y = arms.pop(0), arms.pop(0), arms.pop()
                    p, q = partners[x], partners[z]
                    jump(p, x, v)
                    jump(y, v, x)
                    jump(q, z, v)
                    jump(v, x, p)
                if arms:
                    jump(partners[arms[0]], arms[0], v)
                witness(d - 1 - d//3)
            begin(v)
            k = (d+1)//2
            score = sum(max(0, h-2) for h in heights[:k])
            for j in range(k):
                if heights[j] < 3:
                    break
                if j:
                    jump(paths[-j][0], v, paths[j-1][0])
                path = (v, *paths[j])
                for i in range(2, len(path), 2):
                    jump(path[i], path[i-1], path[i-2])
            if score:
                witness(score)
        else:
            begin(v)
            active = {p[0]: p[1] for p in paths}
            while len(active) >= 2:
                i, j = sorted(active)[:2]
                x, y = active.pop(i), active.pop(j)
                jump(x, i, v)
                jump(j, v, i)
                while (options := adj[y] - hole):
                    u = min(options)
                    jump(u, y, j)
                    if u not in active:
                        break
                    counts["transfers"] += 1
                    y, j = active.pop(u), u
            witness(1 + d//2)
            if d == 1:
                path = paths[0]
                begin(path[0])
                for i in range(2, len(path), 2):
                    jump(path[i], path[i-1], path[i-2])
                witness(heights[0] - 2)
            else:
                begin(v)
                for j in range(d//2):
                    path, short = paths[j], paths[-1-j]
                    jump(short[1], short[0], v)
                    jump(path[0], v, short[0])
                    for i in range(2, len(path), 2):
                        jump(path[i], path[i-1], path[i-2])
                witness(1 + sum(h-1 for h in heights[:d//2]))
    assert max(sums) <= 10*gap + 6


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    results = Counter()
    for graph in small():
        audit(*graph, results)
        results["small"] += 1
    for seed in range(500):
        audit(*larger(seed), results)
        results["large"] += 1
    print(dict(sorted(results.items())))
