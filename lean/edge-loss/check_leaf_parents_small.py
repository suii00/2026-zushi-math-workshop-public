"""Direct rooted play and a local replay for LeafParents.md."""

from collections import Counter, deque
from itertools import combinations

from check_rank_four_inside_small import Board
from check_rank_three_small import graphs
from check_two_theta_small import noncactus


def examples():
    for n, edges in graphs(7):
        if len(edges) == n+2 and noncactus(n, edges):
            for y, z in combinations(range(n), 2):
                yield "small", n, edges, y, z, 0, 0
                if n <= 5:
                    yield "children", n, edges, y, z, 1, 1
    # K4 and a path to a leaf. Both the short six-cycle and longer cycles.
    for m in (1, 3):
        edges = list(combinations(range(4), 2))
        edges += [(0, 4)]+[(4+i, 5+i) for i in range(m)]
        yield "large side", 5+m, edges, 0, 4+m, 0, 0
    # A triangle and a theta graph with paths joining their roots.
    sides = [(0, 1), (1, 2), (2, 0)]+[(u, v) for u in (3, 4) for v in (5, 6, 7)]
    for m in range(3):
        path = [0, *range(8, 8+m), 3]
        yield "both cut", 8+m, sides+list(zip(path, path[1:])), 0, 3, 0, 0


def games():
    cases, excess = Counter(), Counter()
    for name, n, edges, y, z, children, tail in examples():
        assert len(edges) == n+2 and noncactus(n, edges)
        q, v, p = n, n+1, n+2
        h_edges = edges+[(q, y), (v, z)]
        h = Board(n+2, h_edges, q)
        if not h.t or any(s.bit_count() == h.alpha and not (s >> v & 1)
                          for s in h.independent):
            assert name in ("small", "children")
            continue
        r = Board(n, edges, y)
        omit = max(s.bit_count() for s in r.independent if not s & ((1 << y) | (1 << z)))
        assert h.alpha == 2+omit
        attached = [(p, u) for u in (q, v, *range(p+1, p+1+children+tail))]
        b = Board(n+3+children+tail, h_edges+attached, p+1+children if tail else p)
        assert b.alpha == h.alpha+children+tail
        d = b.exact()+b.alpha-b.n
        assert 5*d <= b.n
        cases[name] += 1
        excess[d] += 1
    print("games", sorted(cases.items()), "total", cases.total(), "by d", sorted(excess.items()))


def local(board, word, star):
    queue = deque([(board.full, 0, [])])
    best, seen = None, set()
    while queue:
        s, pos, seq = queue.popleft()
        if (s, pos) in seen:
            continue
        seen.add((s, pos))
        for t, jump in board.ordinary(s):
            queue.append((t, pos, seq+[jump]))
        if pos == len(word):
            if s in board.independent and not (star and s >> board.root & 1):
                if best is None or s.bit_count() > best[0]:
                    best = s.bit_count(), seq
        elif s >> board.root & 1:
            t = s ^ (1 << board.root)
            if word[pos] == "D":
                queue.append((t, pos+1, seq+[(board.root,)]))
            else:
                assert word[pos] == "L"
                for other in board.adj[board.root]:
                    if not s >> other & 1:
                        queue.append((t | (1 << other), pos+1, seq+[(board.root, other)]))
    return best


def replay():
    y = Board(3, [(0, 1), (1, 2), (2, 0)], 0)
    gy, left = local(y, "D", False)
    checks = 0
    for n, edges in graphs(6):
        if len(edges) != n+1 or not noncactus(n, edges):
            continue
        for i in range(n):
            z = Board(n, edges, i)
            result = local(z, "DL", True)
            if result is None:
                continue
            gz, right = result
            offset = y.n
            p, q, v, r = range(offset+n, offset+n+4)
            a, b = y.root, i+offset
            board = Board(r+1, y.edges+[(u+offset, w+offset) for u, w in edges]
                          + [(p, q), (p, v), (q, a), (a, r), (r, b), (b, v)], p)
            assert board.alpha == 3+y.alpha-y.t+z.alpha-z.t
            assert left[0] == (a,) and right[0] == (i,)
            seq = [(r, b, v), (q, a, r)] + left[1:]
            for step in right[1:]:
                shifted = tuple(u+offset for u in step)
                seq.append((r, *shifted) if len(step) == 2 else shifted)
            s = board.full ^ (1 << p) ^ (1 << v)
            for jump in seq:
                options = {j: t for t, j in board.ordinary(s)}
                assert jump in options
                s = options[jump]
            assert s in board.independent and not s >> p & 1
            assert s.bit_count() == gy+gz+1
            checks += 1
    assert checks
    print("U-empty replays", checks)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    games()
    replay()
