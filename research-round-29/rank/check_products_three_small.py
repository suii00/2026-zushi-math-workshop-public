"""Direct rank-three cuts and uncut games beyond a four-point theta graph."""
from collections import Counter
from check_cactus_four_small import alpha, graphs, numbers, parts, rank


def cuts(vs, edges, y):
    def bit(x, a):
        return alpha(a, edges)-alpha(a-{x}, edges)

    if not bit(y, vs):
        return
    for i, (u, v) in enumerate(edges):
        if y not in (u, v) or u not in vs or v not in vs:
            continue
        if len(list(parts(vs, edges[:i]+edges[i+1:]))) != 1:
            continue
        z = u+v-y
        p = next(a for a in parts(vs-{z}, edges) if y in a)
        q = vs-p
        assert len(p) >= 2 and bit(y, p) == 1
        assert all(len(a) >= 2 for a in parts(p-{y}, edges))
        assert rank(p, edges)+rank(q, edges) < rank(vs, edges)
        assert alpha(vs, edges) == alpha(p, edges)+alpha(q-{z}, edges)
        if len(q) == 1 and rank(p, edges) == 2:
            assert sum(z in e and set(e) <= vs for e in edges) == 2
        yield p, q


def samples():
    for n, g in graphs(6):
        if len(g) == n+2:
            yield n, g
    # Three length-three paths; the last two edges force rank three
    # and make the initial root 0 compulsory.
    yield 9, [(0, 1), (1, 4), (4, 7), (0, 2), (2, 5), (5, 7),
              (0, 3), (3, 6), (6, 7), (7, 3), (7, 8)]


def run():
    counts, roots = Counter(), Counter()
    for n, edges in samples():
        vs = set(range(n))
        for y in range(n):
            for p, q in cuts(vs, edges, y):
                counts["first"] += 1
                if len(q) == 1 and rank(p, edges) == 2:
                    counts["bare"] += 1
                    for a, b in cuts(p, edges, y):
                        counts["second"] += 1
                        if len(b) == 1:
                            assert alpha(vs, edges) == alpha(a, edges)
                            counts["paired"] += 1
            if n > 6 and y:
                continue
            for x in (n, n+2):
                graph = edges+[(y, x), (n, n+1), (n, n+2), (n, n+3),
                               (n+1, n+2), (n+1, n+3)]
                for tail in (0, 1):
                    h = graph+([(x, n+4)] if tail else [])
                    size = n+4+tail
                    a, m, d = numbers(size, h, n+4 if tail else x)
                    assert d == m+a-size and 5*d <= size
                    roots[n, tail] += 1
    print("cuts", sorted(counts.items()))
    print("uncut", sorted(roots.items()), "total", roots.total())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    run()
