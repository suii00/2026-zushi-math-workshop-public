"""Full-state verification on small inputs of OptionalEntry.md."""

from collections import Counter
from itertools import combinations

from check_rank_three_small import graphs
from check_rank_four_inside_small import Board
from check_two_theta_small import noncactus


def side(h, q, v):
    # Q is the complement of the component of v in H-q.
    s, todo = {v}, [v]
    while todo:
        a = todo.pop()
        for b in h.adj[a]-s-{q}:
            s.add(b)
            todo.append(b)
    return set(range(h.n))-s


def examples():
    for n, edges in graphs(7):
        if len(edges) != n+2 or not noncactus(n, edges):
            continue
        for q, v in combinations(range(n), 2):
            for size in (1, 2, 3):
                for tail in (0, 1):
                    if n+size+tail <= 9:
                        yield n, edges, q, v, size, tail

    # Theta and tricyclic blocks on one side of an articulation.
    theta = [(u, v) for u in (0, 1) for v in (2, 3, 4)]
    for length, v in ((4, 0), (5, 2), (7, 6)):
        path = [(5+j, 6+j) for j in range(length-1)]
        yield 5+length, theta+path+[(2, 6), (2, 8)], 2, 5+v, 1, 0
    high = theta+[(0, 5), (1, 5)]
    yield 9, high+[(6, 7), (7, 8), (2, 7)], 2, 6, 1, 1
    yield 9, high+[(6, 7), (7, 8), (6, 0)], 6, 2, 1, 1
    yield 8, theta+[(5, 6), (6, 7), (0, 5), (1, 5)], 5, 2, 1, 1
    cycle = [(5, 6), (6, 7), (7, 5), (5, 8), (5, 9)]
    yield 10, theta+cycle+[(0, 8)], 8, 2, 1, 0


def check():
    counts, excess = Counter(), Counter()
    for n, edges, q, v, size, tail in examples():
        h = Board(n, edges, q)
        assert len(edges) == n+2 and noncactus(n, edges)
        hq = h.t
        hv = h.alpha-max(s.bit_count() for s in h.independent if not s >> v & 1)
        neither = max(s.bit_count() for s in h.independent if not s & ((1 << q) | (1 << v)))
        left, right = side(h, q, v), side(h, v, q)
        assert not left & right
        root = n
        body = edges+[(q, root), (v, root)]+[(n+j, n+j+1) for j in range(size-1)]
        g = Board(n+size, body, root)
        assert g.t == (size % 2 and neither == h.alpha)
        if g.t:
            continue
        if not hq or not hv:
            category = "optional"
        elif size == 3:
            category = "tree"
        elif len(left)+len(right) >= 3:
            category = "cut"
        else:
            continue
        if hq and hv:
            assert q not in h.adj[v] and h.alpha-neither in (1, 2)
        assert g.alpha == h.alpha+size//2
        if tail:
            g = Board(n+size+1, body+[(root, n+size)], n+size)
        d = g.exact()+g.alpha-g.n
        assert 5*d <= g.n
        counts[category, tail] += 1
        excess[d] += 1

    print("cases", sorted(counts.items()), "total", counts.total())
    print("by d", sorted(excess.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
