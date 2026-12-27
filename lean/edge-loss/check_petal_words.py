"""Shortest-path and direct witness checks for PetalWords.md."""

from collections import deque
from functools import cache
from itertools import combinations_with_replacement, permutations

Y, U, V, H, T, X, R = range(7)


def board(width):
    adjacent = [set() for _ in range(5+width[0])]

    def edge(a, b):
        adjacent[a].add(b)
        adjacent[b].add(a)

    edge(Y, U)
    edge(U, V)
    edge(R, Y)
    for a in (X, R, *range(7, len(adjacent))):
        edge(a, H)
        edge(a, T)
    petals = []
    for k in width[1:]:
        z = len(adjacent)
        adjacent.extend(set() for _ in range(k+1))
        for i in range(z+1, z+k+1):
            edge(z, i)
            edge(Y, i)
        petals.append(z)
    return adjacent, petals


def formulas(width):
    s = len(width)-1
    b = width[1:].count(2)
    c = int(width[0] == 2)
    return max((3*s-b+6-c+1)//2, (4*s+9-c+2)//3), max(s, 2)


def exposure(triple):
    # Among ordinary jumps this excludes those entirely in the tree YUV.
    return int(Y in triple and any(a > V for a in triple))


def economical(width, petals):
    # Widths of the right petals are sorted, so the first b have width two.
    s = len(petals)
    groups = min(s//3, width[1:].count(2))
    work = list(petals)
    triples = [(work.pop(0), work.pop(), work.pop()) for _ in range(groups)]
    trace = [(X, H)]
    if len(work) % 2 and width[0] == 2:
        z = work.pop()
        trace += [(Y, R, H), (z, z+1, Y), (U, Y, z+1)]
    else:
        trace += [(R, T, X), (U, Y, R)]
        if len(work) % 2:
            z = work.pop()
            trace += [(z, z+1, Y), (R, Y, z+1)]
    for a, b, c in triples:
        trace += [(b, b+1, Y), (a+1, Y, b+1), (c, c+1, Y), (a+2, Y, c+1)]
    while work:
        a, b = work.pop(), work.pop()
        trace += [(a, a+1, Y), (b+1, Y, a+1), (b+2, b, b+1)]
    return trace


def short_word(petals):
    work = list(petals)
    a = work.pop()
    trace = [(X, H), (R, T, X), (a+1, Y, R)]
    if not work:
        return trace + [(V, U, Y), (a+2, Y, a+1), (a+1, a, a+2)]
    trace += [(a+2, a, a+1), (V, U, Y)]
    b = work.pop()
    if len(work) % 2:
        c = work.pop()
        trace += [(b+1, Y, U), (b+2, b, b+1), (c, c+1, Y), (Y, U, V)]
    else:
        trace += [(b+1, Y, a+2), (b+2, b, b+1)]
    while work:
        a, b = work.pop(), work.pop()
        trace += [(a, a+1, Y), (b+1, Y, a+1), (b+2, b, b+1)]
    return trace


def replay(adj, trace):
    s = set(range(len(adj)))
    count = 0
    for step in trace:
        a, b, *target = step
        assert a in s and b in s and b in adj[a]
        if target:
            c, = target
            assert c not in s and c in adj[b]
            s.add(c)
            count += exposure(step)
        else:
            assert a == X
        s.difference_update((a, b))
    assert all(adj[a].isdisjoint(s) for a in s)
    return len(trace), count


def independent_number(adj):
    @cache
    def alpha(s):
        if not s:
            return 0
        a = max(s, key=lambda i: len(adj[i] & s))
        return max(alpha(s-{a}), 1+alpha(s-adj[a]-{a}))
    return alpha(frozenset(range(len(adj))))


def shortest(adj, charge):
    moves = [(0, 1 << X, 0), (1 << X, 0, charge)]
    for a in adj[X]:
        moves += [((1 << X) | (1 << a), 0, charge), (1 << X, 1 << a, charge)]
    for b, neighbors in enumerate(adj):
        for a, c in permutations(neighbors, 2):
            moves.append(((1 << a) | (1 << b), 1 << c,
                          int(charge or exposure((a, b, c)))))
    edges = [(1 << a) | (1 << b) for a, row in enumerate(adj) for b in row if a < b]
    full = (1 << len(adj))-1
    distance = bytearray([255]) * (full+1)
    distance[full] = 0
    queue = deque([full])
    while queue:
        mask = queue.popleft()
        value = distance[mask]
        if all(mask & e != e for e in edges):
            return value
        for take, put, price in moves:
            if mask & take != take or mask & put:
                continue
            dest = mask ^ take ^ put
            if value + price < distance[dest]:
                distance[dest] = value + price
                (queue.append if price else queue.appendleft)(dest)
    raise AssertionError


def tests():
    witnesses = optimal = 0
    for s in range(1, 13):
        for rest in combinations_with_replacement(range(2, 6), s):
            for k in (2, 3, 4, 5):
                w = (k,) + rest
                adj, petals = board(w)
                h, letters = formulas(w)
                assert replay(adj, economical(w, petals))[0] == h
                cost, count = replay(adj, short_word(petals))
                assert count == letters and cost == 4+s+(s+1)//2
                assert 5*(cost-4-s) <= len(adj)
                witnesses += 1
                if len(adj) <= 16 or w == (3, 3, 3, 3):
                    assert independent_number(adj) == 1+sum(w)
                    assert shortest(adj, 1) == h
                    assert shortest(adj, 0) == letters
                    optimal += 1
    print("replay pairs", witnesses, "exact triples", optimal)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    tests()
