"""Loopless, vertex-biconnected multigraphs of rank four.

At most six vertices. Edges are indexed separately even when parallel.
Run with Python 3.12 and assertions enabled.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations


def candidates(d):
    """All multigraphs with the prescribed ordered degrees."""
    n = len(d)
    pairs = list(combinations(range(n), 2))
    remaining = list(d)
    edges = []

    def fill(i):
        if i == len(pairs):
            if not any(remaining):
                yield tuple(edges)
            return
        a, b = pairs[i]
        last = b == n-1
        for k in range(remaining[a] if last else 0,
                       min(remaining[a], remaining[b])+1):
            remaining[a] -= k
            remaining[b] -= k
            edges.extend([(a, b)]*k)
            yield from fill(i+1)
            del edges[len(edges)-k:]
            remaining[a] += k
            remaining[b] += k

    yield from fill(0)


def components(vertices, edges):
    unused = set(vertices)
    while unused:
        seen = {unused.pop()}
        work = list(seen)
        while work:
            u = work.pop()
            for a, b in edges:
                if u != a and u != b:
                    continue
                v = b if u == a else a
                if v in unused:
                    unused.remove(v)
                    seen.add(v)
                    work.append(v)
        yield seen


def connected(vertices, edges):
    return len(list(components(vertices, edges))) == 1


def cactus(vertices, edges):
    # Each component off a vertex may use at most two incident edges.
    answer = all(sum((a == v and b in part) or (b == v and a in part)
                     for a, b in edges) <= 2
                 for v in vertices for part in components(vertices-{v}, edges))
    # Independent check by enumerating connected 2-regular edge subsets.
    counts = Counter()
    for k in range(2, len(vertices)+1):
        for subset in combinations(range(len(edges)), k):
            candidates = [edges[i] for i in subset]
            deg = Counter(a for edge in candidates for a in edge)
            if set(deg.values()) == {2} and connected(set(deg), candidates):
                counts.update(subset)
    assert answer == (max(counts.values(), default=0) <= 1)
    return answer


def image(edge, perm):
    a, b = edge
    return tuple(sorted((perm[a], perm[b])))


def isomorphisms(edges, perms):
    for perm in perms:
        yield tuple(sorted(image(edge, perm) for edge in edges)), perm


def analyze(d, edges, aut):
    vertices = set(range(len(d)))
    branches = {}
    positions = {a: Counter() for a in ['all', 'good', 'orbits', 'good orbits']}
    orbits = positions['orbits']
    good_orbits = positions['good orbits']
    for v in vertices:
        rest = tuple(e for e in edges if v not in e)
        assert connected(vertices-{v}, rest)
        assert len(rest)-len(vertices)+2 == 5-d[v]
        good = cactus(vertices-{v}, rest)
        branches[v] = good
        assert good or d[v] == 3
        positions['all'][d[v]] += 1
        positions['good'][d[v]] += int(good)
        if v == min(g[v] for g in aut):
            orbits[d[v]] += 1
            good_orbits[d[v]] += int(good)
    paths = []
    for e in edges:
        rest = list(edges)
        rest.remove(e)
        assert connected(vertices, rest)
        good = cactus(vertices, rest)
        if good:
            assert all(branches[i] for i in e)
            paths.append(e)
        positions['all'][2] += 1
        positions['good'][2] += int(good)
    for e in sorted(set(edges)):
        if e == min(image(e, g) for g in aut):
            orbits[2] += 1
            good_orbits[2] += int(e in paths)
    name = ''.join(map(str, d))
    code = ' '.join(str(i)+str(j) for i, j in edges)
    good = ''.join(str(i) for i in sorted(vertices) if branches[i]) or '-'
    good_edges = ' '.join(str(i)+str(j) for i, j in paths) or '-'
    print(name, '|', code, '|', good, '|', good_edges)
    return positions


def main():
    totals = {}
    for n in range(2, 7):
        for increasing in combinations_with_replacement((3, 4, 5), n):
            if sum(increasing) != 2*n+6:
                continue
            d = increasing[::-1]
            perms = [g for g in permutations(range(n))
                     if all(d[g[i]] == d[i] for i in range(n))]
            vertices = set(range(n))
            for edges in candidates(d):
                if not connected(vertices, edges):
                    continue
                if any(not connected(vertices-{v}, edges) for v in vertices):
                    continue
                aut = []
                for graph, perm in isomorphisms(edges, perms):
                    if graph < edges:
                        break
                    if graph == edges:
                        aut.append(perm)
                else:
                    totals[d, edges] = analyze(d, edges, aut)
    assert Counter(map(lambda key: len(key[0]), totals)) == {2: 1, 3: 2, 4: 5, 5: 4, 6: 5}
    for (d, edges), row in totals.items():
        no_deletion = not any(row['good'].values())
        assert no_deletion == (len(d) == 6 and len(set(edges)) == 9)
    print('kernels', len(totals), 'no deletion', sum(
        not any(t['good'].values()) for t in totals.values()))
    expected = {2: [17, 3, 129, 6, 48, 3], 3: [15, 8, 58, 19, 25, 9],
                4: [10, 10, 16, 16, 10, 10], 5: [3, 3, 4, 4, 3, 3]}
    for deg in range(2, 6):
        cols = [sum(t[s][deg] > 0 for t in totals.values()) for s in ('all', 'good')]
        cols += [sum(t[s][deg] for t in totals.values())
                 for s in ('all', 'good', 'orbits', 'good orbits')]
        assert cols == expected[deg]
        print('degree', deg, *cols)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    main()
