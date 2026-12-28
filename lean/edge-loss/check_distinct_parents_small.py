"""Check two mandatory leaves by directly solving the enlarged board."""

from collections import Counter
from itertools import chain, combinations

from check_move_to_leaf import numbers
from check_rank_four_all_small import examples
from check_rank_three_small import graphs


def test(n, edges, stats):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    masks = [(1 << a) | (1 << b) for a, b in edges]
    alpha = -1
    must = 0
    for state in range(1 << n):
        if any(state & e == e for e in masks):
            continue
        k = state.bit_count()
        if k > alpha:
            alpha = k
            must = state
        elif k == alpha:
            must &= state
    leaves = [i for i in range(n) if len(adj[i]) == 1 and must >> i & 1]
    for a, b in combinations(leaves, 2):
        if adj[a] == adj[b]:
            continue
        graph = list(edges)+[(n, a), (n, b), (n, n+1)]
        size, _, d = numbers(n+2, graph, n+1, empty=1 << n)
        assert size == alpha+1 and 5*d <= n+2
        stats[len(edges)-n+1] += 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    counts = Counter()
    for n, edges in chain(graphs(7), examples(7)):
        test(n, edges, counts)
    # Ensure the double leaf reduction occurs also in rank four.
    pairs = list(combinations(range(5), 2))[:8]
    extra = [(5, 4), (6, 4), (7, 5), (8, 6)]
    high = Counter()
    test(9, pairs+extra, high)
    assert high[4] >= 1
    print("through seven", sorted(counts.items()), "separate", sorted(high.items()))
