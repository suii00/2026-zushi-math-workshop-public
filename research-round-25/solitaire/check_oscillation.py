"""Independent finite checks of Sections 3 to 5 of oscillation.tex.

The local inequalities only see the five head bits and the vertices
in the move. Test all head bits and a complete exterior with three
vertices of each weight, so every exterior role pattern can occur.
"""
from itertools import combinations, permutations


def cycle(d):
    occupied = set(range(1, 2*d))
    path = [tuple((i, i-1, i-2)) for i in range(2, 2*d, 2)]
    path.append((2*d-1, 0, 1))
    path.extend((i, i+1, i+2) for i in range(1, 2*d-3, 2))
    picture = [set(occupied)]
    for k, (x, y, z) in enumerate(path, start=1):
        assert all((p-q) % (2*d) in {1, 2*d-1} for p, q in [(x, y), (y, z)])
        assert len({x, y, z}) == 3 and {x, y} <= occupied and z not in occupied
        occupied -= {x, y}
        occupied.add(z)
        if k in {d-1, d, len(path)}:
            picture.append(set(occupied))
    assert occupied == {2*d-3}
    if d == 5:
        assert picture == [set(range(1, 10)), {0, 2, 4, 6, 9}, {1, 2, 4, 6}, {7}]


def fork(length):
    head = set(range(5))  # b1, a1, d, a2, b2
    chain = list(range(5, 5+length))
    q = list(range(5+length, 11+length))
    near = set(q[:3])
    adj = [set() for _ in range(length+11)]

    def join(a, b):
        adj[a].add(b)
        adj[b].add(a)

    for path in (list(range(5)), [2] + chain):
        for a, b in zip(path, path[1:]):
            join(a, b)
    for a, b in combinations(q, 2):
        join(a, b)
    for a in near:
        join(chain[-1], a)

    def jumps():
        for y, neighbours in enumerate(adj):
            for x, z in permutations(neighbours, 2):
                yield x, y, z

    # Generate weights backwards from the outside.
    w = {a: 1 + int(a in near) for a in q}
    a, b = 1, 2
    for v in reversed(chain):
        a, b = b, a+b
        w[v] = b
    y, z = a, a+b

    def front(o):
        values = (0, y, z+y, z)
        return (z*(2 in o) + values[(1 in o) + 2*(0 in o)]
                + values[(3 in o) + 2*(4 in o)])

    assert sum(w[i] for i in chain) == 2*b+y-5
    assert sum(w[i] for i in chain[1::2]) == b-2-length % 2
    assert front({0, 2, 4}) == 3*z+2*y

    def score(o):
        return front(o) + sum(w[i] for i in o-head)

    checks = 0
    for x, mid, dest in jumps():
        if {x, mid, dest} & head:
            masks = range(32)
        else:
            masks = (0,)
        for m in masks:
            pegs = {v for v in head if m >> v & 1} | ({x, mid}-head)
            if not {x, mid} <= pegs or dest in pegs:
                continue
            after = pegs - {x, mid} | {dest}
            assert score(after) <= score(pegs)
            if head <= pegs and not head <= after:
                assert front(after) <= 3*z-b
            checks += 1

    # First move when the lone vacancy lies on the head.
    full = set(range(length+11))
    for v in head:
        initial = full-{v}
        candidates = [initial] if v not in {1, 3} else [
            initial - {x, mid} | {v} for x, mid, dest in jumps() if dest == v]
        assert candidates and all(front(o) <= 3*z-b for o in candidates)

    # Add the shortcut, realize the proposed jumps, leave the core unfinished.
    join(2, q[-1])
    occupied = full-{chain[0]}
    steps = [(1, 2, chain[0]), (q[-2], q[-1], 2), (3, 2, q[-1]),
             (chain[1], chain[0], 2)]
    route = chain + q[:2]
    steps.extend((route[i+2], route[i+1], route[i]) for i in range(1, length, 2))
    for x, mid, dest in steps:
        assert x in adj[mid] and dest in adj[mid] and x != dest
        assert {x, mid} <= occupied and dest not in occupied
        occupied -= {x, mid}
        occupied.add(dest)
    assert occupied-set(q) == {0, 2, 4} | set(chain[1::2])
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for d in range(3, 501):
        cycle(d)
    print("cycles", 498, "local comparisons", sum(fork(n) for n in range(2, 201)))
