"""Check the choice of exceptional vertex against all small spanning trees."""

from collections import deque
from itertools import combinations, combinations_with_replacement


def distances(adjacency, start):
    answer = dict.fromkeys(start, 0)
    queue = deque(start)
    while queue:
        u = queue.popleft()
        for v in adjacency[u]:
            if v not in answer:
                answer[v] = answer[u] + 1
                queue.append(v)
    return answer


def check(w, lists):
    # White vertices are 0,...,w-1. Include all edges within the black set.
    black = tuple(range(w, w + len(lists)))
    if len(set().union(*lists)) != w:
        return None
    near = dict(zip(black, lists))
    high = {v for v in black if len(near[v]) >= 3}
    zero = []
    for size in range(1, len(black) + 1):
        for selection in combinations(black, size):
            x = set(selection)
            neighbors = set().union(*(near[v] for v in x))
            gap = len(neighbors) - size - len(x & high)
            if gap < 0 or len(neighbors) <= size:
                return None
            if gap == 0:
                zero.append(x)
    if not zero:
        return None
    core = set.intersection(*zero)
    choices = high & core
    # Compare with every spanning tree, without the neighborhood test.
    n = w + len(black)
    edges = list(combinations(black, 2))
    edges += [(v, i) for v in black for i in near[v]]
    if not choices:
        # Two distinct minimal tight sets also forbid a single exception.
        minimal = [x for x in zero if not any(y < x for y in zero)]
        assert len(minimal) >= 2
    else:
        assert core in zero
    covered = core | set().union(*(near[v] for v in core))
    seen = set()
    best = {p: n for p in covered}
    valid = 0
    for tree in combinations(edges, n - 1):
        adj = [set() for _ in range(n)]
        for a, b in tree:
            adj[a].add(b)
            adj[b].add(a)
        if any(len(near[v] & adj[v]) < 2 for v in black):
            continue
        exceptional = [v for v in high if len(near[v] & adj[v]) == 2]
        if len(exceptional) != 1:
            continue
        v, = exceptional
        dist = distances(adj, [v])
        if len(dist) < n:
            continue
        valid += 1
        seen.add(v)
        assert all(len(near[b] & adj[b]) == 2 + int(b in high and b != v)
                   for b in core)
        for p in covered:
            best[p] = min(best[p], dist[p])
    assert seen == choices
    if not choices:
        return (1, 0, 0, 0, 0, 0, 0)
    inside = [[] for _ in range(n)]
    low = [[] for _ in range(n)]
    for b in core:
        for i in near[b]:
            inside[b].append(i)
            inside[i].append(b)
            if b not in high:
                low[b].append(i)
                low[i].append(b)
    assert distances(inside, choices) == best
    diameter = max(max(distances(low, [p]).values()) for p in covered)
    assert diameter % 2 == 0 and max(best.values()) <= diameter // 2 + 1
    return (0, 1, int(len(choices) >= 2), int(len(core) < len(black)),
            valid, len(best), max(best.values()))


def main():
    pair = [{0, 1}, {0, 1, 2}, {3, 4}, {3, 4, 5}]
    assert check(6, pair) == (1, 0, 0, 0, 0, 0, 0)
    for w in range(2, 6):
        options = [set(i for i in range(w) if m >> i & 1)
                   for m in range(1 << w) if m.bit_count() >= 2]
        row = [0] * 7
        for k in range(1, min(4, 8 - w) + 1):
            for lists in combinations_with_replacement(options, k):
                result = check(w, lists)
                if result is not None:
                    for i, value in enumerate(result):
                        if i == 6:
                            row[i] = max(row[i], value)
                        else:
                            row[i] += value
        print(w, *row, flush=True)


if __name__ == "__main__":
    main()
