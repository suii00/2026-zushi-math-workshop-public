"""A fixed DFS tree can need extra moves even at seven vertices."""

from collections import deque
from itertools import combinations, permutations

from check_unicyclic_small import rooted_trees, attach_tree, solve_component


def distances(n, edges):
    neighbors = [set() for _ in range(n)]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    moves = [(0, 1, 0), (1, 0, 1)]
    for j in neighbors[0]:
        moves += [(1 | (1 << j), 0, 1), (1, 1 << j, 1)]
    moves += [((1 << i) | (1 << j), 1 << k, 1)
              for j in range(n) for i, k in permutations(neighbors[j], 2)]
    full = (1 << n) - 1
    dist = [float("inf")] * (full + 1)
    dist[full] = 0
    queue = deque([full])
    while queue:
        m = queue.popleft()
        for take, fill, cost in moves:
            if m & take != take or m & fill:
                continue
            new = m ^ take ^ fill
            if dist[new] > dist[m] + cost:
                dist[new] = dist[m] + cost
                (queue.append if cost else queue.appendleft)(new)
    return dist


def independent(n, edges):
    pairs = [(1 << i) | (1 << j) for i, j in edges]
    return [s for s in range(1 << n) if all(s & t != t for t in pairs)]


def audit(n):
    trees = pairs = failed = single = 0
    for shape in rooted_trees(n):
        edges = []
        assert attach_tree(shape, 0, 1, edges) == n
        trees += 1
        parent = {j: i for i, j in edges}
        chords = []
        for v in range(1, n):
            w = parent[v]
            while w:
                w = parent[w]
                chords.append((1 << w) | (1 << v))
        choices = independent(n, edges)
        cost = distances(n, edges)
        marks = {}
        for j in choices:
            mark = 0
            for edge in chords:
                if j & edge == edge:
                    mark |= edge
            marks[mark] = min(cost[j], marks.get(mark, float("inf")))
        for i in choices:
            pairs += 1
            m = min(d for r, d in marks.items() if i & r == r)
            failed += m + i.bit_count() > n + n // 5
        for e in chords:
            allowed = [j for j in choices if j & e != e]
            a = max(j.bit_count() for j in allowed)
            single += min(cost[j] for j in allowed) + a > n + n // 5
    print(n, trees, pairs, failed, single)
    assert single == 0
    assert failed == (8 if n == 7 else 0)


def example():
    tree = [(0, 1), (1, 2), (2, 3), (3, 4), (3, 5), (5, 6)]
    candidates = [(1, 5), (2, 6)]
    dist = distances(7, tree)
    assert {j: dist[j] for j in independent(7, tree) if dist[j] <= 4} == {
        34: 4, 84: 4, 85: 3,
    }
    for k in range(3):
        for extra in combinations(candidates, k):
            graph = tree + list(extra)
            terms = independent(7, graph)
            a = max(j.bit_count() for j in terms)
            limited = min(dist[j] for j in terms)
            alpha, m, _, _ = solve_component(7, graph)
            assert a == alpha == 4 and m == 3
            assert limited == {(0, 0): 3, (1, 0): 3, (0, 1): 4, (1, 1): 5}[
                tuple(int(e in extra) for e in candidates)]
            print(extra, a, limited, m)


def one_chord():
    tree = [(0, 1), (1, 2), (1, 3), (3, 4), (4, 5), (4, 6), (6, 7)]
    graph = tree + [(3, 7)]
    dist = distances(8, tree)
    assert {j: dist[j] for j in independent(8, tree) if dist[j] <= 4} == {
        172: 4, 173: 3,
    }
    limited = min(dist[j] for j in independent(8, graph))
    a, m, _, _ = solve_component(8, graph)
    assert (a, limited, m) == (5, 5, 4)
    print((3, 7), a, limited, m)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for n in range(1, 8):
        audit(n)
    example()
    one_chord()
