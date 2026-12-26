"""Direct checks of many simultaneous contacts with q mandatory."""
from collections import Counter
from itertools import combinations, product

from check_cactus_apex_small import direct
from check_tricyclic_contact_small import independent
from check_unicyclic_small import rooted_trees, attach_tree, enumerate_rooted_unicyclic


def graphs(n):
    for t in rooted_trees(n):
        edges = []
        assert attach_tree(t, 0, 1, edges) == n
        yield edges
    for _, _, _, edges in enumerate_rooted_unicyclic(n):
        yield edges


def verify():
    counts = Counter()
    # Q is a three-vertex path with its endpoint q mandatory.
    # P is an edge or a three-vertex path rooted at an endpoint p.
    for n in range(4, 8):
        for edges in graphs(n):
            sets = independent(n, edges)
            alpha = max(s.bit_count() for s in sets)
            holes = set()
            for s in sets:
                if s.bit_count() != alpha:
                    continue
                remaining = [i for i in range(n) if not (s >> i & 1)]
                for k in range(3, len(remaining)+1):
                    holes.update(combinations(remaining, k))
            for y, psize, x in product(sorted(holes), (2, 3), ((0,), range(n))):
                offset = psize+3
                fixed = [(i, i+1) for i in range(offset-1) if i != psize-1]
                fixed.append((0, psize))
                fixed.extend((offset+min(i, j), offset+max(i, j)) for i, j in edges)
                fixed.extend((0, offset+i) for i in x)
                fixed.extend((psize, offset+j) for j in y)
                a, m, forced = direct(offset+n, fixed)
                assert not forced and a == alpha+3
                assert 5*(m+a-offset-n) <= offset+n
                counts[n, len(y)] += 1
    print('mandatory by order and contacts', sorted(counts.items()), 'total', counts.total())


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    verify()
