"""Direct play, decomposition and the D-to-UL conversion in CyclePair.md."""

from collections import Counter
from itertools import combinations, combinations_with_replacement

from check_rank_four_inside_small import Board, core
from check_rank_three_small import graphs
from check_two_theta_small import noncactus


def cases():
    for n, edges in graphs(7):
        if len(edges) != n:
            continue
        choices = [pair for pair in combinations(range(n), 2)
                   if noncactus(n+1, edges+[(n, a) for a in pair])]
        for a, b in combinations_with_replacement(choices, 2):
            yield n, edges, a, b, 0
            if n <= 5:
                yield n, edges, a, b, 2
    # Both contacts of each new vertex off the cycle. Both theta cuts.
    left = [(0, 1), (1, 2), (2, 3), (3, 0), (1, 4), (3, 5), (4, 6), (5, 7),
            (0, 8), (2, 9)]
    for x, y in ((8, 9), (1, 3)):
        yield 12, left+[(x, 10), (y, 11)], (4, 5), (8, 9), 0


def parts(board, allowed):
    remaining = set(allowed)
    while remaining:
        first = remaining.pop()
        seen, todo = {first}, [first]
        while todo:
            for u in board.adj[todo.pop()] & remaining:
                todo.append(u)
                seen.add(u)
                remaining.remove(u)
        yield seen


def alpha(board, vertices):
    mask = sum(1 << x for x in vertices)
    return max(s.bit_count() for s in board.independent if not s & ~mask)


def induced(board, vertices):
    return [(a, b) for a, b in board.edges if a in vertices and b in vertices]


def replay(board, p, q, u, w, v, far):
    order = [v]+sorted(far-{v})
    edges = [(order.index(a), order.index(b)) for a, b in induced(board, far)]
    sub = Board(len(order), edges, 0)
    moves, score = sub.trace("D", False)
    assert moves[0] == (0,)
    occupied = set(range(board.n))
    sequence = [(p, q), (v, u, q), (w, q, p), (p, q)]
    sequence += [tuple(order[i] for i in jump) for jump in moves[1:]]
    for k, move in enumerate(sequence):
        a, b, *landing = move
        assert b in board.adj[a] and a in occupied
        if k == 3:  # L
            assert a == p and b not in occupied
            occupied.remove(a)
            occupied.add(b)
            continue
        assert b in occupied
        if landing:
            c, = landing
            assert c in board.adj[b] and c not in occupied
            occupied.add(c)
        else:
            assert k == 0 and a == p
        occupied.difference_update((a, b))
    assert p not in occupied and not any(occupied.issuperset(e) for e in board.edges)
    assert board.n+5*(len(occupied)-board.alpha) == score+4


def extensions():
    # U and W are points, and v lies on a cycle or between two bridges.
    # Both sets of omitted edges can be large and avoid v.
    shapes = [[(0, 1), (1, 2), (2, 3), (3, 0), (1, 4)],
              [(0, 1), (1, 2), (0, 3), (3, 4)],
              [(0, 1), (1, 2), (2, 3), (3, 0), (1, 4), (1, 5), (5, 6), (6, 1)]]
    ranks = Counter()
    for edges in shapes:
        n = 1+max(max(e) for e in edges)
        choices = [part for i in range(max(2, n-3), n)
                   for part in combinations(range(1, n), i)]
        far = Board(n, edges, 0)
        assert far.t
        u, w, q, p = range(n, n+4)
        for a, b in combinations_with_replacement(choices, 2):
            links = [(u, k) for k in a]+[(w, k) for k in b]
            h = Board(n+3, edges+links+[(q, u), (q, w)], q)
            if not h.t:
                continue
            assert h.alpha == 1+far.alpha
            g = Board(n+4, h.edges+[(p, q), (p, 0)], p)
            assert g.alpha == h.alpha and not g.t
            assert 5*(g.exact()+g.alpha-g.n) <= g.n
            ranks[len(g.edges)+1-g.n] += 1
    print("extended ranks", sorted(ranks.items()), "total", ranks.total())


def check():
    cuts, by_d, replayed = Counter(), Counter(), 0
    for n, edges, a, b, extra in cases():
        cycle = core(n, edges)
        if cycle.intersection(b) and not cycle.intersection(a):
            a, b = b, a
        q, v, p = n, n+1, n+2
        h_edges = edges+[(q, i) for i in a]+[(v, i) for i in b]
        h = Board(n+2, h_edges, q)
        if not h.t or any(s.bit_count() == h.alpha and not s >> v & 1
                          for s in h.independent):
            assert n <= 7
            continue
        u, w = a
        groups = list(parts(h, set(range(n+2))-{q, u, w}))
        far = next(part for part in groups if v in part)
        left, right = {u}, {w}
        uc, wc = h.adj[u]-{q}, h.adj[w]-{q, u}
        assert uc & far and wc & far
        for part in groups:
            if part == far:
                continue
            if wc & part:
                right.update(part)
                wc.remove(min(wc & part))
            else:
                left.update(part)
                uc.remove(min(uc & part))
        assert all(len(h.adj[i]-{q}) >= 2 for i in uc | wc)
        ranks = [len(induced(h, part))-len(part)+1 for part in (left-{u}, right-{w}, far)]
        # Restore one bridge per component on each private side.
        for i, vertices in enumerate((left-{u}, right-{w})):
            ranks[i] += len(list(parts(h, vertices)))-1
        assert sum(ranks)+len(uc)+len(wc) == 4
        assert ranks[0] <= 1 and ranks[1] <= 1
        assert alpha(h, far) == alpha(h, far-{v})+1
        assert h.alpha == 1+alpha(h, left-{u})+alpha(h, right-{w})+alpha(h, far)
        body = h_edges+[(p, q), (p, v)]
        g = Board(n+3, body, p)
        assert g.t == 0 and g.alpha == h.alpha
        if ranks[2] == 2:
            assert not cycle.intersection(a+b)
            assert set(b) <= far and len(uc) == len(wc) == 1
            key = "theta leaves" if all(len(h.adj[i] & far) == 2 for i in b) else "theta branch"
        elif len(left)+len(right) > 2:
            key = "side"
        elif min(len(uc), len(wc)) == 1:
            key = "points"
        elif v in uc | wc:
            key = "adjacent"
            assert len(h.adj[v] & far) == 1
            replay(g, p, q, u if v in uc else w, w if v in uc else u, v, far)
            replayed += 1
        else:
            key = "two bridges"
            assert len(h.adj[v] & far) == 2
        cuts[key] += 1
        if extra:
            g = Board(n+5, body+[(p, p+1), (p, p+2)], p+2)
            assert g.alpha == h.alpha+2
        d = g.exact()+g.alpha-g.n
        assert 5*d <= g.n
        by_d[d] += 1
    print("cuts", sorted(cuts.items()))
    print("games", by_d.total(), "by d", sorted(by_d.items()), "replays", replayed)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
    extensions()
