"""Direct play for LeafTwins.md, including several ranks above three."""

from collections import Counter
from itertools import combinations

from check_rank_four_inside_small import Board
from check_rank_three_small import graphs


def examples():
    for n, edges in graphs(7):
        if len(edges) != n+2:
            continue
        for y in range(n):
            yield n, edges, y, 0, 0
            if n <= 5:
                yield n, edges, y, 1, 1
    # A cactus at y and a theta on the other side, or the reverse.
    point = 1, []
    cycle = 3, [(0, 1), (1, 2), (2, 0)]
    theta = 5, [(u, v) for u in (0, 1) for v in (2, 3, 4)]
    theta_leaf = 6, theta[1]+[(2, 5)]
    for (a, left), (b, right) in ((point, theta_leaf), (cycle, theta), (theta, cycle)):
        for y in range(min(a, 3)):
            for c in range(1, b+1):
                for subset in combinations(range(b), c):
                    edges = left+[(u+a, v+a) for u, v in right]+[(y, u+a) for u in subset]
                    yield a+b, edges, y, 0, 0
    # Several cycles sharing one vertex, and a theta on the other side.
    flower = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]
    yield 10, flower+[(u+5, v+5) for u, v in theta[1]]+[(0, u) for u in range(5, 10)], 0, 0, 0


def check():
    ranks, excess = Counter(), Counter()
    for n, edges, y, children, tail in examples():
        r = Board(n, edges, y)
        q, v, p = n, n+1, n+2
        body = edges+[(p, q), (p, v), (q, y), (v, y)]
        g = Board(n+3, body, p)
        assert g.t == 0 and g.alpha == r.alpha-r.t+2
        if children or tail:
            attached = [(p, k) for k in range(p+1, p+1+children+tail)]
            g = Board(n+3+children+tail, body+attached, p+1+children if tail else p)
            assert g.alpha == r.alpha-r.t+2+children+tail
        d = g.exact()+g.alpha-g.n
        assert 5*d <= g.n
        ranks[len(g.edges)+1-g.n] += 1
        excess[d] += 1
    print("ranks", sorted(ranks.items()), "total", ranks.total(), "by d", sorted(excess.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
