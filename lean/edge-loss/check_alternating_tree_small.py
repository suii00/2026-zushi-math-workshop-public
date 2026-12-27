"""Check the game directly on examples of AlternatingTree.md."""

from functools import cache
from itertools import combinations

from check_separated_spokes_small import bits


def board(parents, arms, mate, exception=False, distinct=False):
    near = {}

    def edge(p, q):
        near[p] |= q
        near[q] |= p

    def vertex(p=0):
        q = 1 << len(near)
        near[q] = 0
        if p:
            edge(p, q)
        return q

    h = vertex()
    points = [h]
    target = h
    matched = []
    for j in parents:
        b = vertex(points[j])
        a = vertex(b)
        points.append(a)
        target |= a
        matched.append((b, a))
    if mate:
        c = vertex(h)
        matched.append((c, h))
        if exception:
            target |= vertex(c)

    d = 0
    for i, p in enumerate(arms):
        x = vertex(points[p])
        y = vertex(x)
        d |= x | y
        if exception and i == 0:
            assert p == 0
            edge(y, h)
            continue
        a, b = vertex(x), vertex(y)
        if distinct and i == len(arms)-1:
            r, s = vertex(a), vertex(b)
            edge(r, s)
            for u in (x, y):
                edge(u, r)
                edge(u, s)
            target |= a | b
            matched.extend(((r, a), (s, b)))
        else:
            edge(a, b)
            edge(x, b)
            edge(y, a)
            target |= a
            matched.append((b, a))

    @cache
    def numbers(m):
        if not m:
            return 0, 0
        p = m & -m
        a, b = numbers(m-p)
        a = max(a, 1+numbers((m-p) & ~near[p])[0])
        for q in bits(m & near[p]):
            b = max(b, 1+numbers(m-p-q)[1])
        return a, b

    n = len(near)
    full = (1 << n)-1
    alpha, nu = numbers(full)
    assert n-alpha-nu == len(arms)
    assert numbers(full-d) == (alpha, len(matched))
    assert not target & d and target.bit_count() == alpha
    assert not any(near[p] & target for p in bits(target))
    used = 0
    for p, q in matched:
        assert near[p] & q and not used & (p | q)
        used |= p | q
    assert not (d & used) and (target | used | d) == full

    # As in a breadth-first search, a new layer has one fewer peg.
    jumps = set()
    for b in near:
        for a, c in combinations(bits(near[b]), 2):
            jumps.update(((a | b, c), (c | b, a)))
    current = {full-p for p in near}
    for f in range(n-1, 0, -1):
        further = set()
        for s in current:
            moves = [s-p+q for p, q in jumps if s & (p | q) == p]
            if not moves:
                assert 2*f >= alpha >= f
                return n, alpha, nu, f
            further.update(moves)
        current = further
    raise RuntimeError("no terminal state")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for mate in (False, True):
        print("long", mate, board([0, 1, 2], [0, 0, 3], mate), flush=True)
        print("fork", mate, board([0], [0, 0, 1, 1], mate), flush=True)
        print("exception", mate, board([0, 1], [0, 0, 2], mate, True, True),
              flush=True)
