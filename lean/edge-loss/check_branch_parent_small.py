"""Whole-board checks on junctions with positive-rank components."""

from collections import Counter
from itertools import chain, combinations

from check_move_to_leaf import numbers
from check_rank_four_all_small import examples
from check_rank_three_small import graphs


def arms():
    for n, edges in chain(graphs(5), examples(5)):
        rank = len(edges)-n+1
        for k in range(1, n+1):
            r = rank+k-1
            if 1 <= r <= 4:
                for contacts in combinations(range(n), k):
                    yield r, n, edges, contacts


def play(family, fixed):
    size, edges = 2, [(0, 1)]
    for r, n, component, contacts in family:
        assert len(component)-n+len(contacts) == r
        edges += [(size+i, size+j) for i, j in component]
        edges += [(1, size+i) for i in contacts]
        size += n
    assert len(edges) == size+4
    alpha, cost, d = numbers(size, edges, 0, empty=2 if fixed else 0)
    assert 5*d <= size and d == cost+alpha-size
    return d


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    table = list(arms())
    counts = Counter()
    for i, left in enumerate(table):
        for right in table[i:]:
            if left[0]+right[0] != 5 or left[1]+right[1] > 7:
                continue
            counts[tuple(sorted((left[0], right[0])))] += 1
            play((left, right), True)
    print("ordered by input", sorted(counts.items()))
    small = {r: next(arm for arm in table if arm[0] == r) for r in range(1, 5)}
    for parts in ((3, 1, 1), (2, 2, 1), (2, 1, 1, 1), (1, 1, 1, 1, 1)):
        print(parts, play([small[r] for r in parts], True))
    # A rank-four component and a unicyclic component, each attached by a
    # single edge. Both contacts are leaves mandatory in their own graphs.
    large = (4, 6, [(i, j) for i, j in combinations(range(5), 2)
                     if (i, j) not in ((0, 1), (0, 2))]+[(3, 5)], (5,))
    square = (1, 5, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4)], (4,))
    print("two bridges", play((large, square), False))
