"""Direct searches for the three estimates with unrestricted arm endpoints."""

from collections import Counter, deque
from functools import cache
from itertools import permutations

from check_clique_products_small import play
from check_move_to_leaf import numbers
from check_private_cut import f
from check_rank_three_small import graphs


@cache
def data(n, edges, root):
    # Solve from the position after one compulsory D.
    graph = [set() for _ in range(n)]
    for i, j in edges:
        graph[i].add(j)
        graph[j].add(i)
    bit = 1 << root
    pairs = [(1 << i) | (1 << j) for i, j in edges]
    jumps = [(1 << i | 1 << j, 1 << k)
             for j, row in enumerate(graph) for i, k in permutations(row, 2)]
    start = ((1 << n)-1) ^ bit
    dist = {start: 1}
    todo = deque(dist)
    while todo:
        s = todo.popleft()
        k = dist[s]
        if all(s & p != p for p in pairs):
            a, m, _ = numbers(n, edges, root)
            return a, m, k

        def add(q, free=False):
            w = k+int(not free)
            if dist.get(q, 1000) > w:
                dist[q] = w
                (todo.appendleft if free else todo.append)(q)

        for take, put in jumps:
            if s & (take | put) == take:
                add(s ^ take ^ put)
        if s & bit:
            add(s ^ bit)
            for v in graph[root]:
                add(s ^ bit ^ (1 << v))
        else:
            add(s | bit, True)
    raise AssertionError("unreachable")


@cache
def arm(n, edges, y):
    independent, empty, terminals, largest = play(n, edges, [y])
    alpha = largest(independent)
    values = [n+5*(largest(q)-alpha) if q else -1000 for q in terminals]
    row = alpha-largest(empty), *values
    return (alpha, f(row, "U", False), max(f(row, "D", False), f(row, "DD", False)),
            f(row, "DU", False)+5)


def check(n, edges, stats, gaps):
    graph = [set() for _ in range(n)]
    for u, v in edges:
        graph[u].add(v)
        graph[v].add(u)

    def induced(take, root):
        use = sorted(take)
        sub = tuple((use.index(i), use.index(j)) for i, j in edges
                    if i in take and j in take)
        return len(use), sub, use.index(root)

    for x in range(n):
        h = numbers(n, edges, x)[1]
        for y in graph[x]:
            todo = [x]
            for i in todo:
                todo.extend(j for j in graph[i] if j != y and j not in todo)
            if len(todo) in (1, n-1):
                continue
            old = set(todo)
            new = set(range(n))-old
            _, m, start = data(*induced(old, x))
            _, ma, first = data(*induced(old | {y}, x))
            assert ma <= start
            a, u, p, q = arm(*induced(new, y))
            stats[len(graph[y] & old), first-start] += 1
            for i, (cost, score) in enumerate(((m, u), (max(start, first)-1, p),
                                                (max(m, ma), q))):
                if score < -900:
                    continue
                slack = len(new)-score-5*(h-cost+a-len(new))
                assert slack >= 0
                gaps[i, slack == 0] += 1


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions")
    count, hits = Counter(), Counter()
    for size, pairs in graphs(7):
        check(size, pairs, count, hits)
    print("cuts", count.total(), sorted(count.items()))
    print("tight", sorted(hits.items()))
