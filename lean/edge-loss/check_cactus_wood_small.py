"""Direct game distances with up to ten vertices in the rooted tree."""
from collections import Counter
from functools import cache
from itertools import combinations
from check_cactus_apex_small import direct


@cache
def trees(n):
    # Unordered multisets of child trees, in size and index order.
    def pack(left, floor):
        if not left:
            yield ()
            return
        for k in range(floor[0], left+1):
            for j, t in enumerate(trees(k)):
                if (k, j) < floor:
                    continue
                for tail in pack(left-k, (k, j)):
                    yield (t, *tail)

    return tuple(pack(n-1, (1, 0)))


def presentations(n):
    for tree in trees(n):
        edges = []

        def visit(t):
            x = len(edges)
            for child in t:
                edges.append((x, len(edges)+1))
                visit(child)

        visit(tree)
        assert len(edges) == n-1
        leaves = set(range(1, n)) - {a for a, _ in edges}
        alpha, _, _ = direct(n, edges)
        for k in range(4, n-alpha+1):
            for contacts in combinations(range(1, n), k):
                full = edges + [(i, n) for i in contacts]
                value, cost, _ = direct(n+1, full)
                if value != alpha+1:
                    continue
                assert 5*(value+cost-n-1) <= n+1
                yield k, len(leaves.intersection(contacts)) >= 2


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    print(sorted(Counter(case for n in range(8, 11)
                         for case in presentations(n)).items()))
