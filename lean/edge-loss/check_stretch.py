"""Local witnesses for Stretch.md, with an exhaustive two-jump interface test."""
from itertools import product


def check(a, b, c, pegs):
    assert abs(a-b) == abs(c-b) == 1 and a != c
    assert a in pegs and b in pegs and c not in pegs
    pegs.remove(a)
    pegs.remove(b)
    pegs.add(c)


def root_steps(k, kind):
    y = 2*k+1
    pegs = set(range(y+1))
    if kind == "U":
        pegs.difference_update((0, 1))
        for a in range(3, y+1, 2):
            check(a, a-1, a-2, pegs)
    else:
        pegs.remove(y)
        for c in range(y, 1, -2):
            check(c-2, c-1, c, pegs)
        assert 0 in pegs and 1 not in pegs
        pegs.remove(0)
        pegs.add(1)
    assert (y in pegs) == (kind == "L") and 0 not in pegs
    assert pegs-{y} == set(range(1, y, 2))
    assert y-1 not in pegs


def jump(i, j):
    a, b = 2*(i+j+1), 2*j+1
    pegs = set(range(1, a+1))
    for t in range(2, a+1, 2):
        check(t, t-1, t-2, pegs)
    assert pegs & {0, b, a} == {0}
    new = pegs-{0}
    assert len(new) == i+j
    for u in new:
        assert not pegs.intersection((u-1, u+1))
        assert not {0, a}.intersection((u-1, u+1))


def combined(i, j, k, l):
    # U at 0, followed by two jumps in a graph on six old sites.
    # The second jump fills the old source of the first (4).
    base = [0, 1, 2, 3, 4, 5]
    edges = [(0, 1, i), (1, 3, j), (3, 4, k), (4, 2, l), (2, 5, 0)]
    n = len(base)
    adj = {u: set() for u in base}
    paths = []
    for a, b, r in edges:
        path = [a, *range(n, n+2*r), b]
        n += 2*r
        for u, v in zip(path, path[1:]):
            adj.setdefault(u, set()).add(v)
            adj.setdefault(v, set()).add(u)
        paths.append(path)
    pegs = set(adj)
    pegs.remove(0)
    pegs.remove(paths[0][1])
    for path, start in ((paths[0], 1), (paths[1]+paths[2][1:], 0),
                        (paths[3]+paths[4][1:], 0)):
        for t in range(start, len(path)-2, 2):
            c, b, a = path[t:t+3]
            assert {a, c} <= adj[b] and a != c
            assert {a, b} <= pegs and c not in pegs
            pegs.difference_update((a, b))
            pegs.add(c)
    assert pegs.intersection(base) == {1, 4}
    assert len(pegs) == 2+i+j+k+l
    return all(not (adj[u] & pegs) for u in pegs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    for k in range(65):
        for kind in ("U", "L"):
            root_steps(k, kind)
    for i, j in product(range(65), repeat=2):
        jump(i, j)
    for a in product(range(5), repeat=4):
        assert combined(*a)
    # In the old path y-x-2-3 the jump (3,2,x) refills the root.
    # Stretching the U edge by two gives y-v-u-x-2-3. Its extra peg at
    # u is adjacent to the final peg at x. Positions are numbered 0..5.
    pegs = {0, 1, 4, 5}
    check(0, 1, 2, pegs)
    check(5, 4, 3, pegs)
    assert pegs == {2, 3}
    print("root", 2*65, "jump", 65**2, "combined", 5**4)
