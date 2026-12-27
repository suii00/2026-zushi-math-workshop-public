"""Compare the insertion inequalities with direct 0-1 search on both sides."""

from collections import Counter, deque
from functools import cache
from itertools import permutations

from check_clique_products_small import play
from check_move_to_leaf import numbers
from check_private_cut import scores
from check_rank_three_small import graphs


@cache
def filled(n, edges, root):
    # Minimum cost on X when C must occur at least once.
    bit = 1 << root
    graph = [set() for _ in range(n)]
    for i, j in edges:
        graph[i].add(j)
        graph[j].add(i)
    pairs = [(1 << i) | (1 << j) for i, j in edges]
    jumps = [(1 << i | 1 << j, 1 << k)
             for j, row in enumerate(graph) for i, k in permutations(row, 2)]
    dist = {((1 << n)-1, False): 0}
    todo = deque(dist)
    while todo:
        p, seen = todo.popleft()
        k = dist[p, seen]
        if seen and all(p & pair != pair for pair in pairs):
            return k

        def add(q, free=False):
            state = q, seen or free
            value = k+int(not free)
            if dist.get(state, 1000) > value:
                dist[state] = value
                (todo.appendleft if free else todo.append)(state)

        for take, put in jumps:
            if p & (take | put) == take:
                add(p ^ take ^ put)
        if p & bit:
            add(p ^ bit)
            for v in graph[root]:
                add(p ^ bit ^ (1 << v))
        else:
            add(p | bit, True)
    raise AssertionError('unreachable')


@cache
def arm(n, edges, root):
    independent, empty, terminals, largest = play(n, edges, [root])
    alpha = largest(independent)
    values = [n+5*(largest(q)-alpha) if q else -1000 for q in terminals]
    t = alpha-largest(empty)
    return alpha, t, scores((t, *values))


@cache
def exterior(n, edges, root):
    return tuple(numbers(n, edges, root, need=k)[1] for k in range(3)) + (
        filled(n, edges, root),)


def check(n, edges, count, equal):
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
        cost = numbers(n, edges, x)[1]
        for y in graph[x]:
            small = [x]
            for i in small:
                small.extend(j for j in graph[i] if j != y and j not in small)
            if len(small) == 1 or len(small) == n-1:
                continue
            outside = set(small)
            inside = set(range(n))-outside
            a, t, b = arm(*induced(inside, y))
            h = exterior(*induced(outside, x))
            count[t, len(graph[y] & outside) > 1] += 1
            for i in range(4):
                slack = len(inside)-b[i]-5*(cost-h[i]+a-len(inside))
                assert slack >= 0
                equal[i] += int(slack == 0)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    stats, hits = Counter(), Counter()
    for size, pairs in graphs(7):
        check(size, pairs, stats, hits)
    print('cuts', stats.total(), sorted(stats.items()))
    print('tight', sorted(hits.items()))
