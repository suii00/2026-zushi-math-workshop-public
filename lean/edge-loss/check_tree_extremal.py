"""Lower bounds on the moves of extremal trees, and small independent checks."""

from check_block_cost import check
from check_unicyclic_small import attach_tree, rooted_trees, solve_component


def seeds():
    short = [(0, 1), (1, 2)]
    long = [(0, 1), (1, 2), (2, 3), (3, 4), (1, 5), (5, 6), (6, 7)]
    stem = [(0, 1), (1, 2), (2, 3), (1, 4)]
    check("short", 3, short, 0, 0, None, 3, "arm")
    check("long", 8, long, 0, 0, None, 7, "arm")
    for kind in ("record", "game"):
        for t in range(6):
            extra = [(1, i) for i in range(2, 2 + t)]
            check(f"three+{t}", 2+t, [(0, 1)] + extra, 1, 3, "arm", 2+2*t, kind)
            six = [(0, 1), (1, 2), (1, 3), (3, 4), (4, 5)]
            check(f"six+{t}", 6+t, six + [(1, i) for i in range(6, 6+t)],
                  0, 0, None, 7+2*t, kind)
        check("join", 5, stem, 3, 2, "record", 3, kind)


def parameters(n):
    k = (6*n - 1) // 31
    if k == 0:
        return 0, 0, 0, 0
    r = k // 6 + 1
    q = 6*r - 1 - k
    t = n - (5*k + r)
    return k, r, q, t


def build(n):
    """Return edges with root 0. Use a chain of joins, avoiding recursion."""
    k, r, q, t = parameters(n)
    if k == 0:
        return [(0, i) for i in range(1, n)]
    assert 0 <= t <= 5 and 0 <= q <= 5 and q <= 4*r
    edges = []
    nxt = 0

    def seed(j, extra):
        nonlocal nxt
        assert 0 <= j <= 4
        x, y = nxt, nxt+1
        edges.append((x, y))
        nxt += 2
        lengths = (1, 3) if j == 4 else (3,)*j + (8,)*(3-j)
        for size in lengths + (1,)*extra:
            edges.append((y, nxt))
            arm = {1: (), 3: ((0, 1), (1, 2)),
                   8: ((0, 1), (1, 2), (2, 3), (3, 4), (1, 5), (5, 6), (6, 7))}
            edges.extend((nxt+a, nxt+b) for a, b in arm[size])
            nxt += size

    for _ in range(r-1):
        w = nxt + 3
        edges.extend((nxt+a, nxt+b) for a, b in ((0, 1), (1, 2), (2, 3), (1, 4)))
        nxt += 5
        edges.append((w, nxt))
        j = min(4, q)
        seed(j, 0)
        q -= j
        edges.append((w, nxt))
    seed(q, t)
    assert nxt == n and len(edges) == n-1
    return edges


def alpha(n, edges):
    # Parents precede children in the vertex numbering used by build.
    keep, omit = [1]*n, [0]*n
    assert sorted(j for _, j in edges) == list(range(1, n))
    for i, j in sorted(edges, reverse=True):
        assert 0 <= i < j
        keep[i] += omit[j]
        omit[i] += max(omit[j], keep[j])
    return max(keep[0], omit[0])


def audit():
    for n in range(6, 501):
        k, r, q, t = parameters(n)
        assert k == 6*r - 1 - q
        assert n == 31*r - 5 - 5*q + t
        assert alpha(n, build(n)) == 19*r - 3 - 3*q + t
    for n in range(1, 17):
        a, _, d, _ = solve_component(n, build(n))
        assert a == alpha(n, build(n)) and d == (6*n - 1) // 31
    for n in range(1, 12):
        scores = []
        for shape in rooted_trees(n):
            edges = []
            assert attach_tree(shape, 0, 1, edges) == n
            _, _, d, _ = solve_component(n, edges)
            scores.append(d)
        best = max(scores)
        assert best == (6*n - 1) // 31
        print(n, len(scores), best, scores.count(best))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    seeds()
    audit()
