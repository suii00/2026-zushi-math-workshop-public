"""Direct independence numbers, recuts, and uncut games for CactusFromFour.md."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
from check_move_to_leaf import numbers
from check_rank_four_all_small import examples
from check_rank_three_small import graphs


def alpha(vertices, edges):
    vs = sorted(vertices)
    index = {v: i for i, v in enumerate(vs)}
    pairs = [(1 << index[u]) | (1 << index[v]) for u, v in edges
             if u in index and v in index]
    return max(s.bit_count() for s in range(1 << len(vs))
               if not any(s & e == e for e in pairs))


def parts(vertices, edges):
    rest = set(vertices)
    while rest:
        order = [rest.pop()]
        for v in order:
            for u, w in edges:
                if v in (u, w):
                    t = u+w-v
                    if t in rest:
                        order.append(t)
                        rest.remove(t)
        yield set(order)


def rank(vs, edges):
    return 1-len(vs)+sum(u in vs and v in vs for u, v in edges)


def triangle(n, g, p, tail):
    b = g+[(p, n), (n, n+1), (n+1, n+2), (n, n+2)]
    if tail:
        b += [(n, n+3)]
    order = n+3+tail
    a, m, d = numbers(order, b, n+3 if tail else n)
    assert d == m+a-order and 5*d <= order


def recuts():
    for n, edges in graphs(6):
        if len(edges) == n+1:
            yield n, edges
    # A theta component and an edge on opposite sides of y=6.
    yield 7, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (6, 0), (6, 4), (4, 5)]


def run():
    cases, roots = Counter(), Counter()
    for n, edges in recuts():
        s = set(range(n))
        p, q = n, n+1
        for y in s:
            a = alpha(s, edges)
            if a == alpha(s-{y}, edges):
                continue
            for b in combinations(s, 2):
                g = edges+[(q, y), (p, q)]+[(p, u) for u in b]
                if alpha(s|{p, q}, g) > a:
                    continue
                blocks = [d for d in parts(s-{y}, edges) if d.intersection(b)]
                assert 1 <= len(blocks) <= 2 and all(len(d) >= 2 for d in blocks)
                d = set.union(*blocks)
                private = s-d
                r = d|{p}
                assert alpha(private, g) == alpha(private-{y}, g)+1
                assert a == alpha(private, g)+alpha(d, g)
                assert rank(private, g)+rank(r, g) <= 3
                t = alpha(r, g)-alpha(d, g)
                cases[len(blocks), len(private) == 1, t] += 1
                triangle(n+2, g, p, 0)
    for n, edges in examples(6):
        for x in range(n):
            for tail in (0, 1):
                triangle(n, edges, x, tail)
                roots[n, tail] += 1
    print("recuts", sorted(cases.items()))
    print("roots", sorted(roots.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    run()
