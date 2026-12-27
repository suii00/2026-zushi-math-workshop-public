"""Independent rooted play for TwoTheta.md. No use of the table product."""

from collections import Counter
from functools import cache
import sys

from check_rank_three_small import exact, graphs


def noncactus(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    for a, b in edges:
        # Count alternative simple paths for this edge, stopping at two.
        stack, paths = [(a, {a})], 0
        while stack:
            v, used = stack.pop()
            for y in adj[v]-used:
                if y == b:
                    paths += v != a
                    if paths == 2:
                        return True
                else:
                    stack.append((y, used | {y}))
    return False


def load(lines):
    size = int(next(lines))
    rows = [tuple(map(int, next(lines).split())) for _ in range(size)]
    assert rows and all(len(r) == 41 for r in rows)

    @cache
    def mask(column, threshold):
        return sum(1 << i for i, r in enumerate(rows) if r[column] <= threshold)

    def test(t, fields):
        possible = (mask(0, 1) ^ mask(0, 0)) if t else mask(0, 0)
        for j, v in enumerate(fields, 1):
            possible &= mask(j, v)
        assert possible, (t, fields)

    return test


def join(center, side):
    n, edges, x = center
    m, other, y = side
    return n+m, edges+[(n+a, n+b) for a, b in other]+[(x, n+y)], x


def double_examples(theta):
    point = 1, [], 0
    edge = 2, [(0, 1)], 0
    triangle = 3, [(0, 1), (1, 2), (2, 0)], 0
    for first in theta:
        for second in theta:
            direct = join(first, second)
            yield direct, 0
            if direct[0] <= 9:
                yield join(point, direct), 1
    for i, first in enumerate(theta):
        for second in theta[i:]:
            for center in (point, edge, triangle):
                body = join(join(center, first), second)
                if body[0] <= 11:
                    yield body, 0
                if body[0] <= 10:
                    yield join(point, body), 1
                if body[0] == 9:
                    yield join(point, join(edge, body)), 2
    # Two diamonds, a triangle between them and a short tree beyond.
    initial = join(join(triangle, theta[0]), theta[0])
    yield join(edge, initial), 1


def check(lines):
    test_one, test_two = load(lines), load(lines)
    assert not any(line.strip() for line in lines)
    single, double = Counter(), Counter()
    small = []
    for n, edges in graphs(7):
        if len(edges) != n+1 or not noncactus(n, edges):
            continue
        for x, (t, fields) in enumerate(exact(n, edges)):
            test_one(t, fields)
            single[n] += 1
            if n <= 5:
                small.append((n, edges, x))
    for (n, edges, x), depth in double_examples(small):
        order = list(range(n))
        order[0], order[x] = x, 0
        renamed = [(order[a], order[b]) for a, b in edges]
        test_two(*next(exact(n, renamed)))
        double[depth] += 1
    print("one by size", sorted(single.items()), "total", single.total())
    print("two by stem", sorted(double.items()), "total", double.total())
    print("fields", 40*(single.total()+double.total()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check(iter(sys.stdin))
