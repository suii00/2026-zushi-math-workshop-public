"""Direct play and the attachment forest on mixed examples, MatchingCore.md."""
from functools import cache
from itertools import combinations, combinations_with_replacement, product

from check_simplicial_pairs_small import bits, clique, numbers


def components(n, edges):
    labels = list(range(n))
    kept = set()
    for i, (a, b) in enumerate(edges):
        x, y = labels[a], labels[b]
        if x != y:
            kept.add(i)
            labels = [x if j == y else j for j in labels]
    return labels, kept


def solve(atoms, ordinary, adj):
    s = [a[0] for a in atoms if len(a) == 1]
    full = sum(adj)
    alpha, nu = numbers(adj, full)
    assert alpha == len(atoms)
    if 2*nu != len(adj)-len(s):
        return None
    # Always give singletons priority.
    owner = {p: next(i for i, a in enumerate(atoms)
                     if adj[p] & sum(a) == sum(a)) for p in ordinary}
    edges = [(owner[x], owner[y]) for x, y in zip(ordinary[::2], ordinary[1::2])]
    lab, kept = components(len(atoms), edges)
    assert len(set(lab[:len(s)])) == len(s)
    whence = 0
    for i, p in enumerate(ordinary):
        if sum(bool(adj[p] & q) for q in s) >= 2:
            assert i//2 in kept
            whence = 1

    moves = {(p+q, r) for q in adj for p in bits(adj[q]) for r in bits(adj[q]-p)}

    @cache
    def play(k):
        return max((play(k-p+q) for p, q in moves if k & (p | q) == p),
                   default=k.bit_count())

    values = [max(play(full-v) for v in bits(adj[a] | a)) for a in s]
    play.cache_clear()
    assert 2*min(values) >= alpha
    return min(values), whence


def test(s, m):
    n = s + 2*m
    vertices = [1 << i for i in range(n+6)]
    atoms = [(x,) for x in vertices[:s]]
    atoms.extend(tuple(vertices[j:j+2]) for j in range(s, n, 2))
    ordinary = vertices[n:]
    results = []
    for a in product(range(s+m), repeat=6):
        if len(set(a)) != s+m:
            continue
        if any(a.index(j) > a.index(j+1) for j in range(s+m-1) if j != s-1):
            continue
        graph = dict.fromkeys(vertices, 0)
        for i, group in enumerate(atoms):
            clique(graph, list(group)+[x for x, j in zip(ordinary, a) if j == i])
        for x, y in zip(ordinary[::2], ordinary[1::2]):
            clique(graph, (x, y))
        lab, _ = components(s+m, list(zip(a[::2], a[1::2])))
        if len(set(lab)) != 2:
            continue
        labels = list(range(s))+[j for j in range(s, s+m) for _ in range(2)]+list(a)
        for i, j in combinations(range(n+6), 2):
            if j < n or lab[labels[i]] == lab[labels[j]]:
                continue
            adj = dict(graph)
            clique(adj, (vertices[i], vertices[j]))
            result = solve(atoms, ordinary, adj)
            if result is not None:
                results.append(result)
    print(s, m, len(results), sum(t for v, t in results),
          min(v for v, t in results), max(v for v, t in results))


test(2, 1)
test(2, 2)
test(2, 3)


def stars(s):
    # A pair joins all s singletons to the same matching edge.
    # Two other pairs lie in cliques on chosen atoms.
    results = []
    for a, b in combinations_with_replacement(range(s+1), 2):
        vertices = [1 << i for i in range(s+8)]
        atoms = [(p,) for p in vertices[:s]]+[tuple(vertices[s:s+2])]
        ordinary = vertices[s+2:]
        x, y, u, v, w, z = ordinary
        adj = dict.fromkeys(vertices, 0)
        groups = [list(t) for t in atoms]
        groups[s].append(y)
        groups[a].extend((u, v))
        groups[b].extend((w, z))
        for g in groups:
            clique(adj, g)
        clique(adj, (x, y))
        for p in vertices[:s]:
            clique(adj, (x, p))
        value, flag = solve(atoms, ordinary, adj)
        assert flag
        results.append(value)
    print("stars", s, len(results), min(results), max(results))


for s in range(3, 7):
    stars(s)
