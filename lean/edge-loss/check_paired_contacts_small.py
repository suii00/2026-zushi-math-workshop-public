"""Small direct checks for PairedContacts.md, independent of all row operations."""

from collections import Counter
from itertools import combinations

from check_rank_four_inside_small import Board
from check_rank_three_small import graphs
from check_two_theta_small import noncactus


def admissible(n, edges, marks):
    for z in marks:
        rest = [(a, b) for a, b in edges if z not in (a, b)]
        if noncactus(n, rest):
            continue
        for y in marks-{z}:
            # A marked point is on a cycle iff a path in its complement
            # joins two of its neighbours.
            adj = [set() for _ in range(n)]
            for a, b in rest:
                adj[a].add(b)
                adj[b].add(a)
            seen = set()
            for a in adj[y]:
                if a in seen:
                    break
                todo = [a]
                seen.add(a)
                while todo:
                    w = todo.pop()
                    for u in adj[w]-seen-{y}:
                        seen.add(u)
                        todo.append(u)
            else:
                continue
            break
        else:
            return True
    return False


def examples():
    for n, edges in graphs(6):
        s = Board(n, edges, 0)
        for k in range(3, n+1):
            for subset in combinations(range(n), k):
                marks = set(subset)
                if not any(b.bit_count() == s.alpha and not any(b >> y & 1 for y in marks)
                           for b in s.independent):
                    continue
                if admissible(n, edges, marks):
                    yield s, marks
    for n in range(7, 10):
        # A universal extra mark on a path.
        yield Board(n, [(0, y) for y in range(1, n)]
                    + [(y, y+1) for y in range(1, n-1)], 0), {0, *range(2, n-1, 2)}
    # Longer paths with many simultaneously avoidable marks.
    for k in (5, 6, 7):
        edges = [(y, y+1) for y in range(2*k-1)]
        yield Board(2*k, edges, 0), set(range(1, 2*k, 2))


def whole():
    count, excess = Counter(), Counter()
    for s, marks in examples():
        n = s.n
        assert admissible(n, s.edges, marks)
        assert any(b.bit_count() == s.alpha and not any(b >> y & 1 for y in marks)
                   for b in s.independent)
        p, q = n, n+1
        for contacts in ({0}, set(range(n))):
            for tail in range(2 if n <= 7 else 1):
                edges = s.edges+[(p, q)]+[(q, y) for y in marks]+[(p, z) for z in contacts]
                if tail:
                    edges.append((p, n+2))
                board = Board(n+2+tail, edges, n+2 if tail else p)
                assert board.alpha == s.alpha+1+tail and board.t == tail
                d = board.exact()+board.alpha-board.n
                assert 5*d <= board.n
                count[len(marks), tail] += 1
                excess[d] += 1
    print("games", sorted(count.items()), "total", count.total(), "by d", sorted(excess.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    whole()
