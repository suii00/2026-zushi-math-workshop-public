"""Direct shortest paths for ThetaContacts.md, independent of all profile rules."""

from collections import Counter
from itertools import combinations

from check_rank_four_inside_small import Board
from check_rank_three_small import graphs
from check_two_theta_small import noncactus


def examples():
    for n, edges in graphs(6):
        if len(edges) != n+1 or not noncactus(n, edges):
            continue
        for k in (2, 3):
            for contacts in combinations(range(n), k):
                for size in range(1, 4 if k == 2 else 3):
                    for tail in (0, 1):
                        if n+size+tail <= 9:
                            yield n, edges, contacts, size, tail

    base = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
    # Siblings, distinct parents, chains with and without an adjacent
    # contact, then three leaves omitted by a maximum independent set.
    for more, contacts in (
        ([(0, 4), (0, 5), (1, 6)], (4, 5, 6)),
        ([(0, 4), (1, 5), (2, 6)], (4, 5, 6)),
        ([(0, 4), (4, 5), (5, 6)], (0, 5, 6)),
        ([(0, 4), (4, 5), (5, 6)], (0, 4, 6)),
        ([(0, 4), (0, 5), (0, 6), (4, 7), (5, 8), (6, 9)], (7, 8, 9)),
    ):
        for tail in (0, 1):
            yield 4+len(more), base+more, contacts, 1, tail
    # An extra cycle in P and a longer stem at p.
    yield 6, base+[(0, 4), (1, 5)], (4, 5), 5, 2


def check():
    total, excess = Counter(), Counter()
    for n, edges, contacts, size, tail in examples():
        p, order = n, n+size
        part = [(p, p+1)] if size == 2 else []
        for j in range(1, size-1, 2):
            part.extend([(p, p+j), (p, p+j+1), (p+j, p+j+1)])
        body = edges+part+[(p, u) for u in contacts]
        g = Board(order, body, p)
        if contacts == (7, 8, 9):
            assert g.t == 1
        left = Board(size, [(u-n, v-n) for u, v in part], 0)
        for q in contacts:
            side = Board(n, edges, q)
            a = max(s.bit_count() for s in g.independent if not s >> q & 1)
            b = max(s.bit_count() for s in g.independent if not s >> p & 1)
            c = max(s.bit_count() for s in g.independent if not s >> q & 1 and not s >> p & 1)
            h, r = b-c, a-c
            assert b == left.alpha-left.t+side.alpha and h == side.t
            assert g.alpha == c+max(h, r) and g.t == r*(1-h)
        x = p
        for j in range(tail):
            body.append((x, order+j))
            x = order+j
        board = Board(order+tail, body, x)
        d = board.exact()+board.alpha-board.n
        assert 5*d <= board.n
        total[len(contacts), tail] += 1
        excess[d] += 1
    print("contacts and stem", sorted(total.items()), "total", total.total())
    print("by d", sorted(excess.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
