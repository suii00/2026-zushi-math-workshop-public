"""Full-game checks with separated contacts along a path."""
from collections import Counter
from itertools import combinations
from check_cactus_apex_small import direct


def cases():
    for k in (3, 4, 5):
        for n in (2*k+1, 2*k+2):
            for chosen in combinations(range(1, n-1), k):
                if any(i+1 == j for i, j in zip(chosen, chosen[1:])):
                    continue
                free = [i for i in range(n) if i not in chosen]
                decorations = [(0, 0)]
                for size in (1, 2, 3):
                    decorations.extend((i, size) for i in free if n+size < 15)
                for at, size in decorations:
                    h = [(i, i+1) for i in range(n-1)]
                    p = n+size
                    path = [at, *range(n, p)]
                    h.extend(zip(path, path[1:]))
                    if size > 1:
                        h.append((at, p-1))
                    all_edges = h + [(i, p) for i in chosen]
                    alpha, _, _ = direct(p, h)
                    a, _, _ = direct(p+1, all_edges)
                    if a != alpha+1:
                        continue
                    for x in [*free, *range(n, p)]:
                        order = list(range(p+1))
                        order[0], order[x] = x, 0
                        edges = [tuple(sorted((order[i], order[j]))) for i, j in all_edges]
                        b, m, _ = direct(p+1, edges)
                        assert a == b
                        assert 5*(m+b-p-1) <= p+1
                        yield k, size > 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    print(sorted(Counter(cases()).items()))
