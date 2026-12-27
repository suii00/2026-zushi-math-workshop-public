"""Check local extensions of independent sets on cores of minimum degree two."""
from collections import Counter, deque
from itertools import combinations, permutations, product


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        assert a != b and b not in adj[a]
        adj[a].add(b)
        adj[b].add(a)
    return adj


def independent(adj, pegs):
    return all(not (adj[i] & pegs) for i in pegs)


def local(adj, pegs, a, r):
    """Continue by jumps alone. Vertices -1, ..., -r form the new path."""
    occ = pegs | set(range(-r, 0))
    steps = 0

    def edge(i, j):
        if min(i, j) >= 0:
            return j in adj[i]
        if max(i, j) >= 0:
            return min(i, j) == -1 and max(i, j) == a
        return abs(i-j) == 1

    def jump(i, j, k):
        nonlocal steps
        assert edge(i, j) and edge(j, k)
        assert i in occ and j in occ and k not in occ
        occ.symmetric_difference_update((i, j, k))
        steps += 1

    if a not in occ:
        for j in range(2, r+1, 2):
            jump(-j, 1-j, 2-j if j > 2 else a)
        if r >= 2 and adj[a] & occ:
            w = min(adj[a] & occ)
            if r <= 3:
                jump(w, a, -1)
            else:
                z = min(adj[w] - {a})
                jump(a, w, z)
                if adj[z] & occ:
                    jump(min(adj[z] & occ), z, w)
    else:
        z = min(adj[a])
        jump(-1, a, z)
        if adj[z] & occ:
            t = min(adj[z] & occ)
            if r <= 2:
                jump(t, z, a)
            else:
                w = min(adj[t] - {z})
                jump(z, t, w)
                if adj[w] & occ:
                    jump(min(adj[w] & occ), w, t)
        for j in range(3, r+1, 2):
            jump(-j, 1-j, 2-j)
    assert not any(edge(i, j) for i, j in combinations(occ, 2))
    return steps


def extensions():
    stats = Counter()
    for n in range(3, 6):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            adj = graph(n, [e for j, e in enumerate(edges) if mask >> j & 1])
            if min(map(len, adj)) < 2:
                continue  # With at most five vertices the rest are connected.
            stats['cores'] += 1
            sets = [{j for j in range(n) if bits >> j & 1} for bits in range(1 << n)]
            sets = [s for s in sets if independent(adj, s)]
            alpha = max(map(len, sets))
            for a in range(n):
                forced = all(a in s for s in sets if len(s) == alpha)
                for r in range(1, 12):
                    gain = max(len(s) + (r+1-(a in s))//2 for s in sets) - alpha
                    assert gain == (r+1)//2 - (r % 2)*forced
                    for pegs in sets:
                        h = local(adj, pegs, a, r)
                        if a not in pegs:
                            bound = 0 if r == 1 else (1 if r <= 3 else 2)
                        else:
                            bound = 1 if r == 2 else (2 if r == 1 else 2 + r % 2)
                        assert h - r//2 <= bound
                        assert h + gain - r <= bound - (r % 2)*forced
                        stats['trials'] += 1
    print(dict(stats))


def distances(adj, start, root):
    """Full 0-1 BFS. root=None disables all four external operations."""
    moves = []
    for j, neighbors in enumerate(adj):
        for i, k in permutations(neighbors, 2):
            moves.append((1 << i | 1 << j, 1 << k, 1))
    if root is not None:
        x = 1 << root
        moves.extend([(0, x, 0), (x, 0, 1)])
        for j in adj[root]:
            moves.extend([(x | 1 << j, 0, 1), (x, 1 << j, 1)])
    dist = {start: 0}
    queue = deque([start])
    while queue:
        mask = queue.popleft()
        for take, put, cost in moves:
            if mask & (take | put) != take:
                continue
            dest = mask ^ take ^ put
            val = dist[mask] + cost
            if dest not in dist or dist[dest] > val:
                dist[dest] = val
                (queue.append if cost else queue.appendleft)(dest)
    best = min(val for mask, val in dist.items()
               if independent(adj, {i for i in range(len(adj)) if mask >> i & 1}))
    return best, dist


def example(small):
    if small:
        n, a, x = 6, 0, 1
        edges = list(product(range(3), range(3, 6)))
        occupied = {0, 1, 2}
        opening, refill = 3, True
        jumps = [(2, 4, 1), (1, 5, 2)]
    else:
        n, a, x = 10, 4, 0
        edges = [(i, (i+1) % 8) for i in range(8)]
        edges += [(0, 8), (8, 9), (9, 1), (9, 7), (8, 2)]
        occupied = {2, 4, 6, 9}
        opening, refill = 8, False
        jumps = [(2, 1, 0), (4, 3, 2), (6, 5, 4), (0, 7, 6)]
    assert len(edges) == n + 3
    core = graph(n, edges)
    large = graph(n+3, edges + [(a, n), (n, n+1), (n+1, n+2)])
    assert opening in core[x]
    pegs = set(range(n)) - {x, opening}
    for i, j, k in jumps:
        assert i in core[j] and k in core[j]
        assert i in pegs and j in pegs and k not in pegs
        pegs.symmetric_difference_update((i, j, k))
    if refill:
        assert x not in pegs
        pegs.add(x)
    assert pegs == occupied and independent(core, pegs)
    target = sum(1 << i for i in pegs)
    old, dist = distances(core, (1 << n) - 1, x)
    assert old == dist[target] == 1 + len(jumps) == n//2
    more = target | (7 << n)
    plain, _ = distances(large, more, None)
    rooted, _ = distances(large, more, x)
    whole, _ = distances(large, (1 << (n+3)) - 1, x)
    assert plain == 4 and rooted == (3 if small else 4)
    assert whole == n//2 + 1
    print('core', n, 'old', old, 'jumps', plain, 'rooted', rooted, 'full', whole)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    extensions()
    example(True)
    example(False)
