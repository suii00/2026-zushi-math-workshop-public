"""Compare the two margins to independent 0-1 searches on full boards."""

from collections import Counter
from itertools import chain

from check_move_to_leaf import numbers
from check_rank_four_all_small import examples
from check_rank_three_small import MISSING, WORDS, exact, graphs


def charges(w):
    return 5*(w.count("C")+w.count("L")-w.count("U"))


def full(n, edges, y, extra=()):
    x, p = n, n+1
    base = list(edges)+[(x, p), (p, y)]
    for i, parent in enumerate(extra, n+2):
        base.append((i, p+parent))
    total = n+2+len(extra)
    alpha, m, d = numbers(total, base, x, empty=1 << p)
    assert d == m+alpha-total
    return total-5*d


def small():
    stats = Counter()
    for n, edges in chain(graphs(6), examples(6)):
        for y, (t, fields) in enumerate(exact(n, edges)):
            # Direct enumeration of the seventeen prescribed words.
            hands = (1, 1, 2, 3, 2, 2, 2, 2, 1, 1, 4, 4, 3, 3, 3, 3, 2)
            j = max(fields[2*i]+5*(1-s)-charges(WORDS[i])
                    for i, s in enumerate(hands) if fields[2*i] != MISSING)
            r = full(n, edges, y)
            assert r >= 2+j >= -t
            stats["roots"] += 1
            stats["tight"] += r == 2+j
            if n <= 5:
                for extra in ((0,), (0, 1), (0, 1, 2), (0, 1, 1), (0, 1, 0)):
                    assert full(n, edges, y, extra) >= 0
                    stats["trees"] += 1
    print("small", sorted(stats.items()))


def sharp():
    # y=0 with neighbour 1, which has two five-vertex square arms.
    edges = [(0, 1)]
    for i in (2, 7):
        edges.append((1, i))
        edges.extend((i+a, i+b) for a, b in
                     ((0, 1), (1, 2), (1, 3), (2, 4), (3, 4)))
    board = edges+[(12, 13), (13, 0)]
    results = (numbers(14, board, 12), numbers(14, board, 12, empty=1 << 13),
               numbers(15, board+[(13, 14)], 12, empty=1 << 13))
    assert results == ((8, 8, 2), (8, 9, 3), (9, 9, 3))
    print("sharp", results)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    small()
    sharp()
