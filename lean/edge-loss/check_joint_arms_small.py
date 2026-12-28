"""Solve both sides and the entire joined board without profiles."""

from collections import Counter
from itertools import chain

from check_rank_four_all_small import examples
from check_rank_four_inside_small import Board
from check_rank_three_small import graphs


def test():
    sides = []
    for n, edges in chain(graphs(5), examples(5)):
        for root in range(n):
            sides.append(Board(n, edges, root))
    counts, excess = Counter(), Counter()
    for i, y in enumerate(sides):
        if len(y.edges)-y.n+1 != 4:
            continue
        for z in sides[:i+1]:
            n = y.n+z.n+1
            edges = y.edges+[(a+y.n, b+y.n) for a, b in z.edges]
            edges.extend([(n-1, y.root), (n-1, y.n+z.root)])
            a = Board(n, edges, n-1)
            assert a.t == (1-y.t)*(1-z.t)
            assert a.alpha == y.alpha+z.alpha+a.t
            d = a.exact()+a.alpha-n
            assert 5*d <= n
            counts[len(edges)-n+1] += 1
            excess[d] += 1
    print("by rank", sorted(counts.items()))
    print("by d", sorted(excess.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    test()
