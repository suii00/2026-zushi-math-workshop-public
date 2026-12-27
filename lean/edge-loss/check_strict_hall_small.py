"""Minimal rooted subtrees, orientations and board checks for StrictHall.md."""

from itertools import product
from math import factorial

from check_odd_class_small import bits, clique, numbers, play


def supports(s):
    # Partial partitions into marked singletons and marked pairs.
    if not s:
        yield ()
        return
    u = s & -s
    yield from supports(s-u)
    for v in (0, *bits(s-u)):
        for t in supports(s-u-v):
            yield (u+v, *t)


def rooted(parent):
    # The root is bit 0. A singleton represents a pair with one anchor.
    paths = [1]
    for i, p in enumerate(parent, 1):
        paths.append(paths[p] | 1 << i)
    return paths


def orient(paths, sets):
    cones = []
    for s in sets:
        u, v = s & -s, 1 << (s.bit_length()-1)
        cones.append(paths[u.bit_length()-1] | paths[v.bit_length()-1])
    best = min(t.bit_count() for t in cones)
    count = 0
    for j, t in enumerate(cones):
        if t.bit_count() != best:
            continue
        used = t
        for i, s in enumerate(sets):
            if i == j:
                continue
            a = s & ~used
            assert a
            used |= a & -a
        count += 1
    return count


def small(m):
    cases = choices = boards = 0
    marks = [q for q in supports((1 << m)-1) if q]
    for parent in product(*(range(i) for i in range(1, m))):
        paths = rooted(parent)
        for sets in marks:
            cases += 1
            choices += orient(paths, sets)
            if 2 <= len(sets) and m <= 4 and 2*m-1+2*len(sets) <= 14:
                board(parent, sets)
                boards += 1
    assert cases == factorial(m-1)*len(marks)
    return cases, choices, boards


def board(parent, sets):
    m = len(parent)+1
    n = 2*m-1+2*len(sets)
    g = {1 << j: 0 for j in range(n)}
    groups = {1 << j: [1 << j] for j in range(m)}
    for i, p in enumerate(parent, 1):
        z = 1 << (m+i-1)
        clique(g, (1 << p, z))
        groups[1 << i].append(z)
    for j, s in enumerate(sets):
        x = 1 << (2*m-1+2*j)
        clique(g, (x, 2*x))
        groups[s & -s].append(x)
        groups[1 << (s.bit_length()-1)].append(2*x)
    for group in groups.values():
        clique(g, group)
    full = sum(g)
    alpha, nu = numbers(g, full)
    f = play(g, full)
    assert alpha == m and nu == n//2 and n-alpha-nu == len(sets)
    assert alpha >= f and 2*f >= alpha
    return n, alpha, nu, f


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for size in range(1, 7):
        print("rooted", size, *small(size))
    for parent, family in [
            ((0, 1, 2, 3, 4), (9, 18, 36)),
            ((0, 1, 2, 3, 4), (33, 18, 12)),
            ((0, 1, 2, 3, 4), (17, 10, 4)),
            ((0, 0, 0, 0, 0), (18, 36, 9))]:
        print("board", parent, family, board(parent, family))
