"""Four tricyclic kernels with short subdivisions. See Tricyclic.md."""
from collections import Counter
from itertools import combinations

from check_cactus_apex_small import direct
from check_unicyclic_small import solve_component


KERNELS = {
    'parallel': [(0, 1)]*4,
    'mixed': [(0, 1)]*2+[(0, 2)]*2+[(1, 2)],
    'simple': list(combinations(range(4), 2)),
    'double': [(0, 1)]*2+[(2, 3)]*2+[(0, 2), (1, 3)],
}


def subdivisions(kernel, limit):
    # Nondecreasing lengths within each family of parallel paths.
    def rec(i, n, edges, prev):
        if i == len(kernel):
            assert len(edges) == n+2 == len(set(edges))
            yield n, edges
            return
        a, b = kernel[i]
        lower = max(1, prev) if i and kernel[i-1] == kernel[i] else 0
        for extra in range(lower, limit-n+1):
            path = [a, *range(n, n+extra), b]
            more = [tuple(sorted(edge)) for edge in zip(path, path[1:])]
            yield from rec(i+1, n+extra, edges+more, extra)

    yield from rec(0, max(v for _, v in kernel)+1, [], 0)


def verify():
    counts = Counter()
    costs = Counter()
    dual = 0
    for name, kernel in KERNELS.items():
        for n, edges in subdivisions(kernel, 10):
            for p in range(n):
                for stem in (0, 1):
                    graph = edges+([(p, n)] if stem else [])
                    size = n+stem
                    root = n if stem else p
                    order = list(range(size))
                    order[root], order[0] = order[0], order[root]
                    permuted = [tuple(sorted((order[a], order[b]))) for a, b in graph]
                    a, m, _ = direct(size, permuted)
                    if size <= 7:
                        assert (a, m) == solve_component(size, graph, root)[:2]
                        dual += 1
                    d = a+m-size
                    assert 5*d <= size
                    counts[name] += 1
                    costs[d] += 1
    print('kernels', dict(counts))
    print('d', sorted(costs.items()), 'total', costs.total(), 'dual', dual)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    verify()
