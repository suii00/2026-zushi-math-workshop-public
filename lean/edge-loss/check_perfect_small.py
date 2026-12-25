"""All rooted trees through order 12 with a perfect matching."""
from collections import Counter

from check_half_small import graph, match, root_scores, walk


def levels(limit):
    # Rooted unordered trees as multisets of their rooted children.
    shapes = []

    def fill(left, first, chosen):
        if not left:
            yield chosen
            return
        for i in range(first, len(shapes)):
            size, tree = shapes[i]
            if size > left:
                return
            yield from fill(left-size, i, chosen+(tree,))

    for n in range(1, limit+1):
        gen = list(fill(n-1, 0, ()))
        shapes.extend((n, t) for t in gen)
        yield n, gen


def inspect(n, tree, counts):
    edges = []
    todo = [tree]
    for i, children in enumerate(todo):
        for child in children:
            edges.append((i, len(todo)))
            todo.append(child)
    assert len(todo) == n
    adj = graph(n, edges)
    _, color = walk(adj, set(range(n)))
    parts = [{i for i in color if color[i] == j} for j in range(2)]
    if len(parts[0]) != len(parts[1]):
        return
    k = match(adj, *parts)
    if k is None:
        return
    strong = len(adj[0]) >= 3 or (len(adj[0]) == 2 and len(adj[dict(k)[0]]) >= 2)
    s = root_scores(adj, 0, parts)
    counts['matched'] += 1
    counts['strong'] += strong
    counts['tight strong'] += strong and s == n//2
    counts['negative'] += s < n//2
    assert s >= n//2 - (not strong), (tree, s)


if __name__ == '__main__':
    counts = Counter()
    for n, trees in levels(12):
        if n % 2 == 0:
            for tree in trees:
                inspect(n, tree, counts)
            print(n, len(trees), dict(counts))
