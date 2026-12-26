"""All small rooted theta graphs with the entrance inside a path."""
from collections import Counter
from functools import cache
from itertools import product

from check_unicyclic_small import attach_tree, rooted_trees, solve_component


@cache
def sequences(n):
    """A path with one arbitrary rooted tree at each position, n vertices total."""
    if n == 0:
        return ((),)
    return tuple(
        (t,) + rest
        for size in range(1, n + 1)
        for t in rooted_trees(size)
        for rest in sequences(n - size)
    )


def codes(n):
    # The first three paths run from x through p, from the neighbour of p
    # to the left junction, and from the other neighbour to the right one.
    # The remaining two list only internal vertices, in left-to-right order.
    for i in range(1, n - 2):
        for j in range(1, n - i - 1):
            for k in range(1, n - i - j):
                for l in range(n - i - j - k + 1):
                    sizes = i, j, k, l, n - i - j - k - l
                    for stem, left, right, a, b in product(*map(sequences, sizes)):
                        if a > b:
                            continue
                        flip = tuple(sorted((a[::-1], b[::-1])))
                        if (left, right, (a, b)) <= (right, left, flip):
                            yield stem, left, right, a, b


def build(code):
    edges, blocks, paths = [], [], []
    nxt = 0
    for path in code:
        nodes = []
        for tree in path:
            v = nxt
            nxt = attach_tree(tree, v, v + 1, edges)
            blocks.append(frozenset(range(v, nxt)))
            if nodes:
                edges.append((nodes[-1], v))
            nodes.append(v)
        paths.append(nodes)
    stem, left, right, *arms = paths
    p = stem[-1]
    edges.extend(((p, left[0]), (p, right[0])))
    for arm in arms:
        if not arm:
            edges.append((left[-1], right[-1]))
        else:
            edges.extend(((left[-1], arm[0]), (arm[-1], right[-1])))
    return nxt, edges, paths, {min(b): b for b in blocks}


def audit(n, edges, paths, blocks):
    # Independent number on vertex subsets by the include/exclude recurrence.
    adj = [set() for _ in range(n)]
    for i, j in edges:
        assert i != j and j not in adj[i]
        adj[i].add(j)
        adj[j].add(i)
    assert len(edges) == n + len(paths) - 4

    @cache
    def alpha(vs):
        if not vs:
            return 0
        v = min(vs)
        return max(alpha(vs - {v}), 1 + alpha(vs - {v} - adj[v]))

    stem, left, right = paths[:3]
    p = stem[-1]
    g = frozenset(range(n)).difference(*(blocks[v] for v in stem[:-1]))
    b = blocks[p]
    h = g - b
    t = alpha(g) - alpha(g - {p})
    tp = alpha(b) - alpha(b - {p})
    for leg, other in ((left, right), (right, left)):
        q, v = leg[0], other[0]
        c = blocks[q]
        s = h - c
        assert len(s) >= 2
        a = alpha(c) - alpha(c - {q})
        z = alpha(h) - alpha(h - {q})
        r = alpha(g - c) - alpha(g - c - {p})
        assert z <= a and t == r * (1 - z)
        assert alpha(g - c) + alpha(c) - a * r - alpha(g) == a * (1 - r) * (1 - z)
        assert alpha(h) + alpha(b) - tp * z - alpha(g) == (tp - r) * (1 - z)
        if len(leg) >= 2 and len(c) == len(b) == 1:
            j = leg[1]
            d = blocks[j]
            k = s - d
            aa = alpha(d) - alpha(d - {j})
            zz = alpha(s) - alpha(s - {j})
            rr = 1 - alpha(k) + alpha(k - {v})
            assert len(k) >= 2 and zz <= aa
            assert alpha(g) == alpha(d) + alpha(k) - aa + 1 + t
            assert alpha(h) + zz - alpha(g) == zz - t >= 0
            assert aa * rr - t >= 0
    return alpha(frozenset(range(n))), t


def main():
    counts, mandatory = Counter(), 0
    slack = 100
    for n in range(4, 10):
        for code in codes(n):
            n1, edges, paths, blocks = build(code)
            assert n1 == n
            exact, t = audit(n, edges, paths, blocks)
            a, _, d, _ = solve_component(n, edges)
            assert a == exact and 5 * d <= n
            counts[n] += 1
            mandatory += t
            slack = min(slack, n - 5 * d)
    print("orders", *[counts[n] for n in range(4, 10)])
    print("rooted", sum(counts.values()), "mandatory", mandatory, "minimum_slack", slack)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
