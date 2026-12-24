"""Maximize the number of common edges of three Sun circles."""
from functools import lru_cache
from itertools import combinations
from math import isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def edge_set(cycle):
    return {tuple(sorted((x, y))) for x, y in zip(cycle, cycle[1:]+cycle[:1])}


def paths(n, mandatory):
    neighbors = {x: [] for x in range(1, n+1)}
    for i, j in mandatory:
        neighbors[i].append(j)
        neighbors[j].append(i)
        if max(len(neighbors[i]), len(neighbors[j])) > 2:
            return []
    seen = set()
    parts = []
    for x, adj in neighbors.items():
        if len(adj) > 1 or x in seen:
            continue
        path = [x]
        seen.add(x)
        while True:
            nxt = [y for y in neighbors[path[-1]] if y not in seen]
            if not nxt:
                break
            path.append(nxt[0])
            seen.add(nxt[0])
        parts.append(tuple(path))
    # The mandatory set has fewer than n edges, so any cycle is proper.
    return parts if len(seen) == n else []


def extend(parts, legal):
    neighbors = {x: set() for part in parts for x in part}
    for i, j in legal:
        neighbors[i].add(j)
        neighbors[j].add(i)
    start = parts[0][0]
    orientations = []
    for i, part in enumerate(parts):
        orientations.append((1 << i, part))
        if len(part) > 1:
            orientations.append((1 << i, part[::-1]))

    @lru_cache(None)
    def finish(last, remaining):
        if not remaining:
            return () if start in neighbors[last] else None
        for bit, segment in orientations:
            if (bit & remaining) and segment[0] in neighbors[last]:
                tail = finish(segment[-1], remaining ^ bit)
                if tail is not None:
                    return segment + tail
        return None

    tail = finish(parts[0][-1], (1 << len(parts))-2)
    finish.cache_clear()
    return None if tail is None else parts[0] + tail


def solve(n):
    graphs = [set() for _ in range(3)]
    for i, j in combinations(range(1, n+1), 2):
        for edges, m in zip(graphs, (i*j-1, 2*i*j-1, 2*i*j+1)):
            if prime(m):
                edges.add((i, j))
    common = sorted(set.intersection(*graphs))
    cap = min(len(common), 2*(n//3))
    for k in range(cap, -1, -1):
        for mandatory in combinations(common, k):
            parts = paths(n, mandatory)
            if not parts:
                continue
            cycles = []
            for graph in graphs:
                cycle = extend(parts, graph)
                if cycle is None:
                    break
                assert sorted(cycle) == list(range(1, n+1))
                assert set(mandatory) <= edge_set(cycle) <= graph
                cycles.append(cycle)
            if len(cycles) == 3:
                assert set.intersection(*map(edge_set, cycles)) == set(mandatory)
                return k, cycles
    return None, []


for n in range(6, 25):
    k, cycles = solve(n)
    print("n", n, "bound", 2*(n//3), "optimum", k, "cycles", *cycles, flush=True)
