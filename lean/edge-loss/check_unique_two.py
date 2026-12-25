"""Problem 13. Root-preserving edge exchanges and the price of a full head.

Python 3.12. The terminal state in each table is forced by independence.
The transitions are those in tight13cycle_check.py, with arbitrary root.
"""
from collections import deque
from itertools import combinations, permutations
from check_relative_two import data


def graph(tree, r):
    edges, least = data(tree)
    n0 = 1 - least
    tail = [0] + list(range(n0, n0+r))
    edges = {(-b, -a) for a, b in edges} | set(zip(tail, tail[1:]))
    return edges, n0+r, tail[-1]


def adjacency(edges, n):
    g = [set() for _ in range(n)]
    for v, w in edges:
        g[v].add(w)
        g[w].add(v)
    return g


def isomorphic(edges, other, n, root):
    g = adjacency(edges, n)
    h = adjacency(other, n)
    if sorted(map(len, g)) != sorted(map(len, h)):
        return False

    def extend(partial):
        if len(partial) == n:
            return True
        if not partial:
            v = root
            choices = {root}
        else:
            # g is connected, so a new vertex with a mapped neighbour exists.
            left = set(range(n)) - partial.keys()
            v = max(left, key=lambda i: (len(g[i] & partial.keys()), len(g[i])))
            w = next(iter(g[v] & partial.keys()))
            choices = h[partial[w]] - set(partial.values())
        for x in choices:
            if (len(g[v]) == len(h[x])
                    and all((s in g[v]) == (t in h[x]) for s, t in partial.items())
                    and extend(partial | {v: x})):
                return True
        return False

    return extend({})


def exchanges(tree, r):
    edges, n, root = graph(tree, r)
    for add in combinations(range(n), 2):
        if add in edges or (r and root not in add):
            continue
        for remove in sorted(edges):
            if r and root not in remove:
                continue
            if isomorphic(edges, edges - {remove} | {add}, n, root):
                yield add, remove


def certify(tree, r, add):
    edges, n, root = graph(tree, r)
    if add is not None:
        edges.add(add)
    adj = adjacency(edges, n)
    full = (1 << n) - 1
    top = 1 << root
    target = {1, 3, 5, 6, 8, 9, 11} if tree else {1, 3, 5, 6, 8, 10}
    if r:
        assert tree and r == 4
        target |= {12, 14}
    if any(v in target and w in target for v, w in edges):
        return "clash"

    jumps = [(1 << a | 1 << b, 1 << c)
             for b in range(n) for a, c in permutations(adj[b], 2)]

    def internal(s):
        for take, put in jumps:
            if s & take == take and not s & put:
                yield s ^ take ^ put

    # Initial hole inside, and no crossing yet.
    before = {full ^ (1 << i) for i in range(n)}
    stack = list(before)
    while stack:
        for t in internal(stack.pop()):
            if t not in before:
                before.add(t)
                stack.append(t)

    # First crossing, including the case of an initial hole outside.
    starts = [(full ^ top ^ (1 << i), 0) for i in adj[root]] + [(full ^ top, 2)]
    for s in before:
        if not s & top:
            starts.append((s ^ top, 3))
        else:
            for i in adj[root]:
                if not s >> i & 1:
                    starts.append((s ^ top ^ (1 << i), 2))

    def transitions(s, h):
        for t in internal(s):
            yield t, h
        if not s & top:
            yield s ^ top, h+3
        else:
            yield s ^ top, max(h, 2)
            for i in adj[root]:
                yield s ^ top ^ (1 << i), max(0, h-2) if s >> i & 1 else h+2

    bound = {}
    queue = deque()

    def relax(s, h):
        if h < bound.get(s, float("inf")):
            bound[s] = h
            queue.append(s)

    for s, h in starts:
        relax(s, h)
    while queue:
        s = queue.popleft()
        for t, v in transitions(s, bound[s]):
            relax(t, v)

    # These inequalities, including those for unused states, suffice.
    assert len(bound) == 1 << n
    for s, h in starts:
        assert bound[s] <= h
    for s, h in bound.items():
        for t, v in transitions(s, h):
            assert bound[t] <= v
    return bound[sum(1 << v for v in target)]


def main():
    expected = {
        (True, 0): [(0, 11, 0, 9, 9), (2, 5, 2, 3, 9), (2, 8, 2, 6, 9),
                    (3, 5, 3, 4, "clash"), (6, 8, 6, 7, "clash"), (9, 11, 9, 10, "clash")],
        (True, 4): [(5, 15, 14, 15, 17), (8, 15, 14, 15, 17), (11, 15, 14, 15, 28)],
        (False, 0): [(1, 3, 1, 2, "clash"), (1, 4, 1, 2, 5), (1, 5, 1, 2, "clash"),
                     (6, 8, 6, 7, "clash"), (6, 9, 6, 7, 5), (6, 10, 6, 7, "clash")],
    }
    for tree in (True, False):
        name = "T" if tree else "C"
        base = certify(tree, 0, None)
        assert base == 9
        print(name, "unmodified", base)
        for r in range(5):
            results = [(*p, *q, certify(tree, r, p)) for p, q in exchanges(tree, r)]
            assert results == expected.get((tree, r), [])
            print(name, r, [row[-1] for row in results])


if __name__ == "__main__":
    main()
