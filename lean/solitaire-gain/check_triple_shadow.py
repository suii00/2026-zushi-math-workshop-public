"""TripleShadow.md: sparse subgraphs, direct tests and a sharp example."""
from collections import Counter
from functools import cache
from itertools import combinations
from random import Random


def marks(core, outside, limit):
    """Return retained stars as a dictionary keyed by old vertex labels.

    core: number of vertices in the cover, numbered from zero.
    outside: sequence of nonempty neighbour sets in the cover.
    limit: maximal size of the initial peg set in the dual problem.
    """
    cap = 2*limit-1
    counts = Counter(i for row in outside for i in row)
    keep = {}
    seen = Counter()
    for j, ns in enumerate(outside, core):
        assert ns and set(ns) <= set(range(core))
        if min(counts[i] for i in ns) <= limit:
            keep[j] = set(ns)
        for r in range(1, 4):
            for t in combinations(sorted(ns), r):
                if seen[t] < cap:
                    keep.setdefault(j, set()).update(t)
                    seen[t] += 1
    return keep


def sizes(core, edges, outside, limit):
    """All possible starting cover sizes together with their traces on core."""
    adj = [0]*(core+len(outside))
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    links = []
    for j, ns in enumerate(outside, core):
        for i in ns:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
        links.append(adj[j])

    @cache
    def win(p):
        if not p & (p-1):
            return True
        for i, nb in enumerate(adj):
            if p >> i & 1:
                w = nb & p
                while w:
                    u = w & -w
                    w ^= u
                    a = nb & ~p
                    while a:
                        v = a & -a
                        a ^= v
                        if win(p ^ u ^ v ^ (1 << i)):
                            return True
        return False

    ans = set()
    for s in range(1 << core):
        if s.bit_count() > limit or any(not (s & ((1 << i) | (1 << j)))
                                         for i, j in edges):
            continue
        fixed = s
        pool = []
        for j, x in enumerate(links, core):
            if x & ~s:
                fixed |= 1 << j
            else:
                pool.append(1 << j)
        for d in range(limit-fixed.bit_count()+1):
            if any(win(fixed | sum(extra)) for extra in combinations(pool, d)):
                ans.add((s, fixed.bit_count()+d))
    win.cache_clear()
    return ans


def direct():
    rng = Random(28)
    removed = sparse = 0
    for q in range(2000):
        c = rng.randrange(2, 7)
        k = rng.randrange(2, 5)
        edges = [(i, rng.randrange(i)) for i in range(1, c)]
        outside = [tuple(rng.sample(range(c), rng.randint(1, c)))
                   for _ in range(16)]
        out = list(marks(c, outside, k).values())
        removed += len(out) < len(outside)
        sparse += sum(map(len, out)) < sum(map(len, outside))
        assert sizes(c, edges, outside, k) == sizes(c, edges, out, k)
    print('direct', q+1, removed, sparse)


def sharp():
    # Core S,x,y, seven separate vertices on the subdivided path.
    edges = {(0, 1), (0, 6), (0, 9), (6, 10), (9, 10)}
    edges |= {(j, 10+i) for i in range(1, 8) for j in (i, i+1)}
    types = [(i,) for i in range(9)]+[(0, 3), (0, 4), (3, 4)]
    # Base occupancy and multiplicities of occupied outside types.
    moves = []
    for a, b in edges:
        for u, v in ((a, b), (b, a)):
            targets = [t for j, t in edges if j == v and t != u]
            targets += [j for j, t in edges if t == v and j != u]
            for w in targets:
                moves.append((u, v, w))
    for i, ns in enumerate(types, 18):
        for v in ns:
            for j, t in edges:
                if v in (j, t):
                    x = j+t-v
                    moves.extend(((x, v, i), (i, v, x)))
            for w in ns:
                if v != w:
                    moves.append((v, i, w))
            for j, ns2 in enumerate(types, 18):
                if v in ns2:
                    moves.append((i, v, j))
    todo = [(1,)*9+(v, 1-v)+(0,)*19 for v in (0, 1)]
    seen = set(todo)
    for state in todo:
        assert sum(state) >= 2
        for i, j, w in moves:
            if not state[i] or not state[j] or (w < 18 and state[w]):
                continue
            new = list(state)
            new[i] -= 1
            new[j] -= 1
            new[w] += 1
            t = tuple(new)
            if t not in seen:
                seen.add(t)
                todo.append(t)
    print('no triple', len(seen), sorted(Counter(map(sum, seen)).items()))
    # A single new vertex 18, ordinary rules only.
    with_three = edges | {(i, 18) for i in (0, 3, 4)}

    @cache
    def replay(p):
        if len(p) == 1:
            return ()
        for i, j in sorted(with_three):
            for a, b in ((i, j), (j, i)):
                if a not in p or b not in p:
                    continue
                for x, y in sorted(with_three):
                    w = x+y-b
                    if b in (x, y) and w not in p:
                        end = replay(p-{a, b} | {w})
                        if end is not None:
                            return ((a, b, w),)+end
        return None
    for hole in (9, 10):
        path = replay(frozenset(range(9)) | {hole})
        if path:
            print('triple', hole, path)
            return
    raise AssertionError


if __name__ == '__main__':
    sharp()
    direct()
