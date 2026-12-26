"""Test the decomposition and actual one-hole plays independently of branch tables."""

from collections import Counter
from itertools import combinations
from check_small_fans import tables
from check_two_gaps_small import verify


def main():
    n = 10
    # The two cliques occupy 0..3 and 6..9. Keep the edge 4--5.
    # The marked pairs are 2--3 and 6--7. The common neighbour is 4.
    cliques = list(range(4)) + list(range(6, 10))
    fixed = set(combinations(range(4), 2)) | set(combinations(range(6, 10), 2))
    fixed.update({(3, 4), (4, 5), (4, 6)})
    extra = [tuple(sorted((c, i))) for c in (4, 5) for i in cliques
             if tuple(sorted((c, i))) not in fixed]
    assert len(extra) == 14
    at, sizes, pair = tables(n)
    avoid = at[2] | at[3] | at[4] | at[6] | at[7]
    count = Counter()
    for mask in range(1 << len(extra)):
        edges = fixed | {e for i, e in enumerate(extra) if mask >> i & 1}
        # A perfect matching is given by 01,23,45,67,89. Removing 23 and
        # 67 leaves a perfect matching on H. The three cliques bound alpha.
        candidates = sizes[3] & ~avoid
        for e in edges:
            candidates &= ~pair[e]
        if candidates:
            verify(n, edges, count)
    assert count["graphs"] == count["gap two"] > 0
    assert count["separated only"] > 0
    print("graphs, separated only, half tight",
          count["graphs"], count["separated only"], count["tight"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    main()
