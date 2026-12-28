"""Direct checks of D with a final discharge, DL, and UC across a cut."""

from collections import Counter
from functools import cache
from itertools import chain

from check_move_to_leaf import numbers
from check_private_cut import f
from check_rank_four_all_small import examples
from check_rank_three_small import exact, graphs
from check_restored_neighbor_small import data


@cache
def arm(n, edges, y):
    alpha = numbers(n, edges, y)[0]
    t, fields = list(exact(n, edges))[y]
    return alpha, (t, *fields)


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
            first = data(*induced(old | {y}, x))[2]
            alpha, v = arm(*induced(new, y))
            stats[len(graph[y] & old)] += 1
            for word, cost, extra in (("D", m, 1), ("DL", max(start, first), 0),
                                      ("UC", max(start, first), 1)):
                score = f(v, word, False)
                if score == -1000:
                    continue
                rhs = 5*(cost+extra+len(new)-alpha)+len(new)-score
                assert 5*h <= rhs and rhs % 5 == 0
                gaps[word, 5*h == rhs] += 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    counts, hits = Counter(), Counter()
    for size, pairs in chain(graphs(7), examples(7)):
        check(size, pairs, counts, hits)
    print("cuts", counts.total(), sorted(counts.items()))
    print("tight", sorted(hits.items()))
