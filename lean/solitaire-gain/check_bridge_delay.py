"""A square whose first crossing in the dual cannot be reproduced at cost +1."""
from itertools import permutations, product

# b=0, y=1, a=9, x=10.  Vertices 12,...,19 represent groups of leaves.
CORE = [(0, 1), (1, 2), (2, 3), (3, 0), (2, 4), (3, 5), (5, 6),
        (6, 7), (0, 8), (0, 9), (9, 10), (9, 11)]
SHORT = (1, 10)
SUPPORT = (0, 2, 4, 6, 7, 8, 9, 11)
LEAVES = list(zip(SUPPORT, range(12, 20)))
H = CORE + LEAVES
G = H + [SHORT]
MATCH = LEAVES + [(3, 5), SHORT]
BASE = {0, 2, 3, 4, 6, 7, 8, 9, 11}
WANT = {0, 1, 2, 3}
OLD = [(4, 2, 1), (7, 6, 5), (5, 3, 2), (8, 0, 3), (11, 9, 0)]
NEW = [(8, 0, 12), (7, 6, 5), (5, 3, 0), (12, 0, 8), (4, 2, 3),
       (11, 9, 0), (0, 1, 2)]
TAIL = [(2, 3, 0), (8, 0, 1)]


def jump(edges, start, moves):
    pairs = set(edges) | {(v, u) for u, v in edges}
    s = set(start)
    for a, b, c in moves:
        assert (a, b) in pairs and (b, c) in pairs and a != c
        assert a in s and b in s and c not in s
        s ^= {a, b, c}
    return s


def replay():
    assert sorted(v for e in MATCH for v in e) == list(range(20))
    for edges, s, prefix in [(H, BASE, OLD + [(1, 0, 8)]),
                             (G, BASE | {1}, NEW)]:
        assert all(s & set(e) for e in edges)
        assert jump(edges, s, prefix) == {2, 3, 8}
        w = prefix + TAIL
        assert jump(edges, s, w) == {1}
        # Original direction, with a single hole.
        full = set(range(20))
        assert jump(edges, full - {1}, w[::-1]) == full - s
    assert jump(H, BASE, OLD) == WANT
    assert all(9 not in row for row in OLD[:-1])
    print("replay", len(OLD) + 3, len(NEW) + 2)


def backward():
    # Overapproximation for arbitrary nonempty leaf groups. The source
    # of a forward jump can always be a fresh leaf in this reverse search.
    nb = [[] for _ in range(12)]
    for i, j in G:
        nb[i].append(j)
        if j < 12:
            nb[j].append(i)
    initial = tuple(int(i in WANT) for i in range(20))
    layer = {initial}
    sizes = []
    for k in range(4, 11):
        sizes.append(len(layer))
        new = set()
        for s in layer:
            assert sum(s) == k
            assert not all(s[i] or s[j] for i, j in G)
            if k == 10:
                continue
            for b in range(12):
                if s[b]:
                    continue
                for c in nb[b]:
                    if not s[c]:
                        continue
                    for a in nb[b]:
                        if a < 12 and s[a]:
                            continue
                        q = list(s)
                        q[c] -= 1
                        q[a] += 1
                        q[b] += 1
                        new.add(tuple(q))
        layer = new
    print("abstract reverse", *sizes)
    assert sizes == [1, 7, 43, 199, 821, 2620, 7458]


def forward():
    # Independent check on the 20-vertex graph. Start from every cover
    # of size ten and use actual occupied sets, not leaf multiplicities.
    arcs = set(G) | {(j, i) for i, j in G}
    jumps = [((1 << a) | (1 << b), 1 << c)
             for a, b, c in permutations(range(20), 3)
             if (a, b) in arcs and (b, c) in arcs]
    layer = {sum(1 << i for i in choice) for choice in product(*MATCH)
             if all(i in choice or j in choice for i, j in G)}
    sizes = [len(layer)]
    for _ in range(6):
        layer = {s - take + put for s in layer for take, put in jumps
                 if s & take == take and not s & put}
        sizes.append(len(layer))
    assert sum(1 << i for i in WANT) not in layer
    print("exact forward", *sizes)


if __name__ == "__main__":
    replay()
    backward()
    forward()
