"""Direct tests of the mixed mandatory contacts, including both long arms."""

from collections import Counter
from itertools import combinations

from check_rank_four_inside_small import Board
from check_rank_three_small import graphs
from check_two_theta_small import noncactus


def examples():
    for n, edges in graphs(7):
        if len(edges) == n+1 and noncactus(n, edges):
            for u, w in combinations(range(n), 2):
                for y in range(n):
                    yield "small", n, edges, y, u, w, 0
                    if n <= 5:
                        yield "children", n, edges, y, u, w, 2
    # K2,3 with two paths of length two. A further leaf y meets the
    # interior of one path or a mandatory vertex of K2,3.
    base = [(x, z) for x in (0, 1) for z in (2, 3, 4)]
    for a, b in ((0, 0), (0, 1)):
        for r in (5, 2):
            edges = base+[(a, 5), (5, 6), (b, 7), (7, 8), (r, 9)]
            yield "long arms", 10, edges, 9, 6, 8, 0


def component(board, x, allowed):
    seen = set()
    todo = [x]
    assert x in allowed
    while todo:
        v = todo.pop()
        if v not in seen:
            seen.add(v)
            todo.extend(board.adj[v] & allowed - seen)
    return seen


def alpha(board, vertices):
    mask = sum(1 << i for i in vertices)
    return max(s.bit_count() for s in board.independent if s & ~mask == 0)


def check():
    cases, excess, cuts = Counter(), Counter(), Counter()
    for name, n, edges, y, u, w, extra in examples():
        q, v, p = n, n+1, n+2
        h_edges = edges+[(y, q), (u, v), (w, v)]
        h = Board(n+2, h_edges, q)
        if not h.t or any(s.bit_count() == h.alpha and not s >> v & 1
                          for s in h.independent):
            assert name != "long arms"
            continue
        part = component(h, v, set(range(n+2))-{y, q})
        side = set(range(n+2))-part-{q}
        count = len(h.adj[y] & part)
        assert count >= 1 and len(part) >= 2
        assert alpha(h, side-{y})+alpha(h, part)+1 == h.alpha
        assert alpha(h, part-{v}) == alpha(h, part-{v, u, w}) == alpha(h, part)-1
        rank = sum(a in side and b in side for a, b in h_edges)+1-len(side)
        assert rank in (0, 2)
        if len(side) == 1 and count == 1:
            assert y not in (u, w)
            assert component(h, u, part-{v}) == part-{v}
        cuts[("point" if len(side) == 1 else "theta" if rank else "tree", count)] += 1
        body = h_edges+[(p, q), (p, v)]
        g = Board(n+3, body, p)
        assert not g.t and g.alpha == h.alpha
        if extra:
            g = Board(n+5, body+[(p, p+1), (p, p+2)], p+2)
            assert g.alpha == h.alpha+2
        d = g.exact()+g.alpha-g.n
        assert 5*d <= g.n
        cases[name] += 1
        excess[d] += 1
    print("games", sorted(cases.items()), "total", cases.total(), "by d", sorted(excess.items()))
    print("cuts", sorted(cuts.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
