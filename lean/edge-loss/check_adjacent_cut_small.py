"""Direct check of AdjacentCut.md on all connected labelled graphs up to six."""
from collections import Counter
from functools import cache
from itertools import combinations


def components(graph, vertices):
    unseen = set(vertices)
    out = []
    while unseen:
        part = {unseen.pop()}
        todo = list(part)
        while todo:
            new = graph[todo.pop()] & unseen
            todo.extend(new)
            part.update(new)
            unseen.difference_update(new)
        out.append(part)
    return out


def examine(n, edges, counts):
    graph = [set() for _ in range(n)]
    for a, b in edges:
        graph[a].add(b)
        graph[b].add(a)
    all_vertices = frozenset(range(n))
    if len(components(graph, all_vertices)) != 1:
        return

    @cache
    def independence(vs):
        if not vs:
            return 0
        a = min(vs)
        return max(independence(vs - {a}), 1 + independence(vs - {a} - graph[a]))

    @cache
    def play(board):
        return max((play((board - {a, b}) | {c}) for b in board
                    for a in graph[b] & board for c in graph[b] - board),
                   default=len(board))

    alpha = independence(all_vertices)
    for h in all_vertices:
        leaves = {i for i in graph[h] if len(graph[i]) == 1}
        remaining = all_vertices - {h} - leaves
        for y in graph[h] - leaves:
            parts = components(graph, remaining - {y})
            if len(parts) < 2 or not all(part & graph[y] for part in parts):
                continue
            base = sum(independence(frozenset(part)) for part in parts)
            assert alpha - base - len(leaves) in (0, 1)
            if len(graph[h]) == 1:
                group, bound = "leaf", 2
            elif leaves:
                group, bound = "with leaves", 6
            elif (sum(len(part) >= 2 for part in parts) == 1
                  and alpha == base + 1):
                group, bound = "one nontrivial", 8
            else:
                group, bound = "plain", 6
            d = alpha - play(all_vertices - {h})
            assert 6*d <= 4*(n-alpha) + bound
            assert 3*d <= n + bound//4
            counts[group] += 1


def main():
    counts = Counter()
    for n in range(2, 7):
        edges = list(combinations(range(n), 2))
        for k in range(len(edges)+1):
            for sub in combinations(edges, k):
                examine(n, sub, counts)
    print("labelled through six", sorted(counts.items()))
    counts.clear()
    # Stars with the same central neighbour, with optional chords to the
    # hole, and with zero, one or two further leaves at the hole.
    for a, b, c in ((1, 1, 1), (1, 1, 2), (1, 2, 3), (2, 2, 2), (3, 3, 3)):
        edges = [(0, 1)]
        n = 2
        roots = []
        for size in (a, b, c):
            roots.append(n)
            edges.append((1, n))
            edges.extend((n, j) for j in range(n+1, n+size))
            n += size
        for k in range(4):
            for neighbours in combinations(roots, k):
                for t in range(3):
                    other = [(0, j) for j in (*neighbours, *range(n, n+t))]
                    examine(n+t, edges + other, counts)
    print("120 graphs", sorted(counts.items()))


if __name__ == "__main__":
    main()
