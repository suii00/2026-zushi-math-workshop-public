"""Check the hole criterion in OneEdge.md against ordinary forward play."""
from functools import cache
from itertools import permutations, product


def by_last_edge(adj, w, k):
    # In these small tests the whites are 0,...,w-1. Every black
    # outside the unique black edge is adjacent to exactly two whites.
    terminal = (adj[w] | adj[w + 1]) & set(range(w))
    if k == 2:
        return terminal
    graph = [[] for _ in range(w)]
    for b in range(w + 2, w + k):
        p, q = adj[b]
        graph[p].append((q, b))
        graph[q].append((p, b))

    def components(omit):
        part = [-1] * w
        for v in range(w):
            if not graph[v] or v == omit or part[v] != -1:
                continue
            todo = [v]
            part[v] = v
            while todo:
                here = todo.pop()
                for nxt, _ in graph[here]:
                    if nxt != omit and part[nxt] == -1:
                        part[nxt] = v
                        todo.append(nxt)
        return part

    if len(set(components(None)) - {-1}) != 1:
        return set()
    odd = {v for v in range(w) if len(graph[v]) % 2}
    if len(odd) > 2:
        return set()
    ends = terminal if not odd else {v for v in odd if (odd - {v}) <= terminal}
    possible = set()
    choices = [[] for _ in range(w)]
    for v in ends:
        if not graph[v]:
            continue
        possible.add(v)
        if odd:
            part = components(v)
            degree = [0] * w
            for x, _ in graph[v]:
                degree[part[x]] += 1
        for x, b in graph[v]:
            if not odd or len(graph[v]) == 1 or degree[part[x]] >= 2:
                choices[x].append(b)
    for x, last in enumerate(choices):
        if last:
            possible.update(y for y in adj[x] if len(last) > 1 or y != last[0])
    return possible


def compare(w, k, selected):
    white = set(range(w))
    black = set(range(w, w + k))
    vertices = white | black
    adj = {i: set() for i in vertices}
    for i, j in [(w, w + 1)] + selected:
        adj[i].add(j)
        adj[j].add(i)
    seen = {w}
    while True:
        larger = seen.union(*(adj[i] for i in seen))
        if larger == seen:
            break
        seen = larger
    if seen != vertices:
        return None

    starts = (adj[w] | adj[w + 1]) & white
    possible = starts.copy() if k == 2 else set()
    for order in permutations(range(w + 2, w + k)):
        if not order:
            continue
        active = starts
        for b in order[:-1]:
            active = {y for x in active if x in adj[b] for y in adj[b] if y != x}
        last = order[-1]
        for x in active & adj[last]:
            possible.update(adj[last] - {x})
            possible.update(adj[x] - {last})

    # Start with every position except one occupied. Generate moves directly.
    moves = [(a, b, c) for a, b, c in permutations(vertices, 3)
             if a in adj[b] and c in adj[b]]

    @cache
    def wins(s):
        if len(s) == w:
            return s == white
        for a, b, c in moves:
            if c not in s and a in s and b in s and wins((s - {a, b}) | {c}):
                return True
        return False

    actual = {p for p in vertices if wins(frozenset(vertices - {p}))}
    assert possible == actual
    fast = all(len(adj[b]) == 2 for b in range(w + 2, w + k))
    if fast:
        assert by_last_edge(adj, w, k) == actual
    return len(actual & white), len(actual & black), fast


def specials():
    # Parallel edges, a bridge at a non-leaf end, separate components,
    # a star, and two triangles sharing a vertex.
    cases = [
        [(0, 1), (0, 1), (1, 2)],
        [(0, 1), (0, 1), (1, 2), (2, 3), (2, 3)],
        [(0, 1), (0, 1), (2, 3), (2, 3)],
        [(0, 1), (0, 2), (0, 3)],
        [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)],
    ]
    total = hits = 0
    for pairs in cases:
        w = max(map(max, pairs)) + 1
        k = 2 + len(pairs)
        base = [(v, w + 2 + i) for i, pair in enumerate(pairs) for v in pair]
        for mask in range(1, 1 << w):
            edges = base + [(j, w) for j in range(w) if (mask >> j) & 1]
            result = compare(w, k, edges)
            if result is not None:
                a, b, fast = result
                assert fast
                total += 1
                hits += int(a + b > 0)
    print("specials", total, hits)


def cycles():
    count = hit = 0
    for k in range(2, 9):
        w = k + 1
        for gap in range(1, k):
            # Map the two ends of the extra edge to w and w+1.
            order = [0, gap] + [i for i in range(k) if i not in (0, gap)]
            edges = [(w + j, t) for j, i in enumerate(order)
                     for t in (i, (i + 1) % k)]
            edges.append((w, k))
            a, b, fast = compare(w, k, edges)
            assert fast
            assert bool(a + b) == (gap == 1 or gap == k - 1)
            count += 1
            hit += int(a + b > 0)
    print("cycles", count, hit)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    total = tested = eligible = empty = white_hits = black_hits = 0
    for n in range(3, 8):
        for w in range(1, n - 1):
            edges = list(product(range(w), range(w, n)))
            for mask in range(1 << len(edges)):
                sample = [e for i, e in enumerate(edges) if (mask >> i) & 1]
                result = compare(w, n - w, sample)
                if result is not None:
                    a, b, fast = result
                    eligible += fast
                    total += 1
                    tested += n
                    empty += int(a + b == 0)
                    white_hits += a
                    black_hits += b
    print("small", total, tested, empty, white_hits, black_hits, eligible)
    cycles()
    specials()
