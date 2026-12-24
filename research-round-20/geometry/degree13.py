"""Replay the degree-sum construction, using a separate path search on small cores."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from random import Random


def core_path(left, right, neighbors):
    vertices = left | right
    failed = set()

    def extend(path, unused):
        if not unused:
            return path
        state = (path[-1], frozenset(unused))
        if state in failed:
            return None
        options = unused & neighbors[path[-1]]
        for v in sorted(options, key=lambda v: (len(unused & neighbors[v]), v)):
            result = extend(path+[v], unused-{v})
            if result:
                return result
        failed.add(state)

    for start in sorted(right, key=lambda v: (len(neighbors[v]), v)):
        result = extend([start], vertices-{start})
        if result:
            return result
    raise AssertionError("no spanning path")


def replay(r, t, edges):
    p, q = set(range(r)), set(range(r, r+t))
    neighbors = {i: set() for i in p | q}
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    degree = {i: len(row) for i, row in neighbors.items()}
    if min(degree.values()) < 3:
        return None
    if any(degree[a]+degree[b] < t for a in p for b in q-neighbors[a]):
        return None
    seen = {0}
    while True:
        more = set.union(*(neighbors[i] for i in seen))-seen
        if not more:
            break
        seen.update(more)
    if seen != p | q:
        return None

    rest = q.copy()
    pairs = []
    while len(rest) >= r+3:
        x, z = next((x, z) for x, z in combinations(sorted(rest), 2)
                    if neighbors[x] & neighbors[z])
        pairs.append((x, z))
        rest -= {x, z}
    single = rest.pop() if len(rest) == r+2 else None
    path = core_path(p, rest, neighbors)
    trail = [tuple(sorted(pair)) for pair in zip(path, path[1:])]
    core_edges = sorted((i, j) for i, j in edges if j in rest)
    first = next(e for e in core_edges if path[0] in e and e not in trail)
    last = next(e for e in core_edges if path[-1] in e and e not in trail and e != first)
    occupied = (p | q | edges)-{first}

    def jump(a, b, c):
        assert a != c and a in occupied and b in occupied and c not in occupied
        for u, v in ((a, b), (b, c)):
            if isinstance(u, tuple):
                assert u in edges and v in u
            else:
                assert v in edges and u in v
        occupied.difference_update((a, b))
        occupied.add(c)

    hole = first
    for vertex, source in zip(path, trail+[last]):
        jump(source, vertex, hole)
        hole = source
    for x, z in pairs:
        a = min(neighbors[x] & neighbors[z])
        b = min(neighbors[z]-{a})
        jump(x, (a, x), a)
        jump((a, z), a, (a, x))
        jump((b, z), z, (a, z))
    if single is not None:
        a = min(neighbors[single])
        source = next(e for e in core_edges if a in e and e in occupied)
        jump(single, (a, single), a)
        jump(source, a, (a, single))
    assert occupied <= edges and len(occupied) == len(edges)-(t-r+2)//2
    return min(degree[i] for i in p) + min(degree[j] for j in q) < t


def main():
    for t in range(4, 11):
        count = 0
        # With four vertices on the left, each right vertex misses at most one.
        for absent in combinations_with_replacement(range(-1, 4), t):
            edges = {(i, 4+j) for i in range(4) for j, skip in enumerate(absent) if i != skip}
            count += replay(4, t, edges) is not None
        print("r=4, t", t, "all cases up to right permutations", count)

    # Two K_h,h blocks joined by a single edge, at the equality boundary.
    for h in range(3, 6):
        r = 2*h
        edges = {(i, r+j) for i in range(r) for j in range(r) if i//h == j//h}
        edges.add((0, r+h))
        assert replay(r, r, edges) is not None
    print("balanced single-bridge cases h=3,4,5 passed")

    rng = Random(202613)
    counts = Counter()
    for r in range(5, 9):
        for t in range(r, r+8):
            for _ in range(200):
                edges = {e for e in product(range(r), range(r, r+t)) if rng.randrange(4)}
                result = replay(r, t, edges)
                if result is not None:
                    counts["total"] += 1
                    counts["below"] += result
    assert counts["below"] > 0
    print("seeded trials satisfying the hypotheses", counts["total"],
          "including cases with sum of part minima below t", counts["below"])


if __name__ == "__main__":
    main()
