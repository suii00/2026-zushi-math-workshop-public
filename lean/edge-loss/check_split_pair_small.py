"""Direct verification, including the three interleavings in SplitPair.md."""

from collections import Counter
from itertools import combinations_with_replacement, product

from check_rank_four_inside_small import Board
from check_rank_three_small import graphs


def rows():
    for n, edges in [(1, []), *graphs(5)]:
        if len(edges) > n+1:
            continue
        board = Board(n, edges, 0)
        for a, b in product(range(n), repeat=2):
            def alpha(*excluded):
                mask = sum(1 << i for i in set(excluded))
                return max(s.bit_count() for s in board.independent if not s & mask)
            if alpha(a) == alpha(b) == alpha(a, b):
                yield n, edges, a, b, board.alpha-alpha(a)


def examples():
    for x, y in combinations_with_replacement(rows(), 2):
        if x[0]+y[0] <= 7 and x[4]+y[4] <= 1:
            yield x, y, 0
            if x[0]+y[0] <= 4:
                yield x, y, 2
    # Two theta graphs, including two opposite directions in attached trees.
    theta = [(a, b) for a in (0, 1) for b in (2, 3, 4)]
    arms = theta+[(0, 5), (5, 6)]
    pair = (5, theta, 0, 1, 0)
    same = (5, theta, 0, 0, 0)
    yield pair, pair, 0
    yield same, pair, 0
    yield same, same, 0
    yield (7, arms, 0, 6, 0), (7, arms, 6, 0, 0), 0
    bar = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 5), (5, 3)]
    yield same, (6, bar, 0, 3, 0), 0
    yield (6, bar, 0, 3, 0), (6, bar, 0, 3, 0), 0


def projection(g, vertices, root, word):
    order = [root]+sorted(set(vertices)-{root})
    edges = [(order.index(a), order.index(b)) for a, b in g.edges
             if a in order and b in order]
    part = Board(len(order), edges, 0)
    result = part.trace(word, True)
    if result is None:
        return None
    moves, score = result
    return [tuple(order[v] for v in step) for step in moves], score


def replay(g, q, trace, bound):
    p = g.root
    occupied = set(range(g.n))-{p, q}
    assert q in g.adj[p]
    for a, b, c in trace:
        assert a in occupied and b in occupied and c not in occupied
        assert a != b and a in g.adj[b] and c in g.adj[b]
        occupied.difference_update((a, b))
        occupied.add(c)
    assert p not in occupied and not any(occupied.issuperset(e) for e in g.edges)
    assert g.n+5*(len(occupied)-g.alpha) == bound


def common(g, q, v, xs, ys, x, y, delta, counts):
    for word in ("D", "DD"):
        one = projection(g, xs, x, word)
        other = projection(g, ys, y, "U")
        if not one or not other:
            continue
        a, b = v, q
        moves = []
        for step in one[0]:
            if step == (x,):
                moves.append((a, x, b))
                a, b = b, a
            else:
                moves.append(step)
        (root, z), *tail = other[0]
        assert root == y
        moves.extend([(z, y, b), *tail])
        replay(g, q, moves, one[1]+other[1]+3+5*delta)
        counts[word] += 1


def one_common(g, q, v, xs, ys, x, u, y, delta, counts):
    rest = set(ys)-{u}
    reached, todo = {y}, [y]
    while todo:
        for z in (g.adj[todo.pop()] & rest)-reached:
            reached.add(z)
            todo.append(z)
    if reached != rest:
        return
    first = projection(g, xs, x, "U")
    second = projection(g, rest, y, "U")
    if not first or not second:
        return
    (root, a), *left = first[0]
    (other, b), *right = second[0]
    assert root == x and other == y
    p = g.root
    moves = [(a, x, q), *left, (u, q, p), (v, p, q), (b, y, v), *right]
    replay(g, q, moves, first[1]+second[1]+4+5*delta)
    counts["U"] += 1


def check():
    excess, replays, groups = Counter(), Counter(), Counter()
    for left, right, extra in examples():
        a, ex, ux, ax, i = left
        b, ey, uy, ay, j = right
        uy, ay = uy+a, ay+a
        q, v, p = a+b, a+b+1, a+b+2
        xs, ys = range(a), range(a, a+b)
        edges = ex+[(r+a, t+a) for r, t in ey]+[(q, ux), (q, uy), (v, ax), (v, ay)]
        h = Board(p, edges, q)
        assert h.t and all(s >> v & 1 for s in h.independent if s.bit_count() == h.alpha)
        assert h.alpha == Board(a, ex, ux).alpha+Board(b, ey, ay-a).alpha+2-i-j
        body = edges+[(p, q), (p, v)]
        g = Board(p+1, body, p)
        assert g.t == 0 and g.alpha == h.alpha
        if ux == ax and uy == ay:
            common(g, q, v, xs, ys, ux, uy, i+j, replays)
            common(g, q, v, ys, xs, uy, ux, i+j, replays)
        elif ux == ax:
            one_common(g, q, v, xs, ys, ux, uy, ay, i, replays)
        elif uy == ay:
            one_common(g, q, v, ys, xs, uy, ux, ax, j, replays)
        if extra:
            g = Board(p+3, body+[(p, p+1), (p, p+2)], p+2)
            assert g.alpha == h.alpha+2
        d = g.exact()+g.alpha-g.n
        assert 5*d <= g.n
        groups[(ux == ax)+(uy == ay)] += 1
        excess[d] += 1
    print("common", sorted(groups.items()), "total", groups.total(), "by d", sorted(excess.items()))
    print("replays", sorted(replays.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
