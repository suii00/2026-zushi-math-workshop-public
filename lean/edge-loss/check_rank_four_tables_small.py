"""Cross-check RankFourTables.md with all 40 exact fields on small graphs."""

from collections import Counter
from functools import cache
from itertools import chain
import sys

from check_rank_four_all_small import examples
from check_rank_three_small import exact, graphs
from check_root_bundles import read_rows


def check(rows):
    assert len(rows) == 19916
    assert all(len(v) == 41 and v[1] == -1000 for v in rows)

    @cache
    def allowed(column, threshold):
        return sum(1 << i for i, r in enumerate(rows) if r[column] <= threshold)

    mandatory = allowed(0, 1) ^ allowed(0, 0)
    graphs_per_rank, roots = Counter(), Counter()
    for n, edges in chain(graphs(7), examples(7)):
        rank = len(edges)-n+1
        assert 0 <= rank <= 4
        graphs_per_rank[rank] += 1
        for t, values in exact(n, edges):
            possible = mandatory if t else allowed(0, 0)
            for j, score in enumerate(values, 1):
                possible &= allowed(j, score)
            assert possible, (n, edges, t, values)
            roots[rank] += 1
    print("graphs", sorted(graphs_per_rank.items()))
    print("roots", sorted(roots.items()), "fields", 40*roots.total())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    with open(sys.argv[1]) as source:
        check(read_rows(source))
        assert not source.read().strip()
