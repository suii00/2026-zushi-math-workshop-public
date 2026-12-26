"""Replay the two upper bounds in BinaryFans.md with literal triples."""

from itertools import product


def shapes(k):
    if not k:
        yield True, ()
    for i in range(k):
        for cycle, left, right in product((False, True), shapes(i), shapes(k-1-i)):
            yield cycle, (left, right)


def replay(left, right, odd):
    # 0 is the head vertex, 1 is the first vertex of the path.
    edges = {frozenset((0, 1))}
    children = {}

    def build(shape):
        cycle, sub = shape
        x = 2 + 5 * len(children)
        for a, b in [(0, 1), (1, 2), (1, 3), (3, 4)] + [(2, 4)] * cycle:
            edges.add(frozenset((x+a, x+b)))
        children[x] = ()
        children[x] = tuple(map(build, sub))
        for a in children[x]:
            edges.add(frozenset((x+4, a)))
        return x

    x = build(left)
    q1 = len(children)
    y = build(right)
    q = len(children)
    edges.update((frozenset((0, x)), frozenset((0, y))))
    hole_branch = children[x][0] if odd else x
    pegs = set(range(5*q + 2)) - {hole_branch + 1}
    outer = []

    def jump(i, j, k):
        assert len({i, j, k}) == 3
        assert frozenset((i, j)) in edges and frozenset((j, k)) in edges
        assert i in pegs and j in pegs and k not in pegs
        pegs.difference_update((i, j))
        pegs.add(k)

    def request(letter):
        if letter == "F":
            assert 1 not in pegs
            pegs.add(1)
        else:
            assert letter == "S" and 1 in pegs and 0 not in pegs
            pegs.remove(1)
            pegs.add(0)
        outer.append(letter)

    def pair(z):
        # The first child receives UC, the other D.
        if children[z]:
            a, b = children[z]
            jump(a+1, a, z+4)
            jump(b, z+4, a)
            after_uc(a)
            after_d(b)

    def after_uc(z):
        jump(z+4, z+3, z+1)
        jump(z, z+1, z+3)
        pair(z)

    def after_d(z):
        jump(z+3, z+1, z)
        if children[z]:
            a, b = children[z]
            jump(a, z+4, z+3)
            jump(b+1, b, z+4)
            jump(z+3, z+4, b)
            after_d(a)
            after_uc(b)
        else:
            jump(z+2, z+4, z+3)

    z = hole_branch
    jump(z+4, z+3, z+1)
    jump(z, z+1, z+3)
    pair(z)
    if odd:
        a, b = children[x]
        jump(x+3, x+4, a)
        jump(x, x+1, x+3)
        jump(y, 0, x)
        request("S")
        jump(0, x, x+1)
        jump(x+1, x+3, x+4)
        jump(b, x+4, x+3)
        after_d(b)
        request("F")
        request("S")
        request("F")
        jump(1, 0, x)
        request("F")
    else:
        jump(1, 0, x)
        request("F")
        request("S")
        jump(y, 0, 1)
    after_d(y)
    assert "".join(outer) == ("SFSFF" if odd else "FS")
    assert 1 in pegs and 0 not in pegs
    assert not any(edge <= pegs for edge in edges)
    assert len(pegs & set(range(x, y))) == 2*q1+1+odd
    assert len(pegs) == 2*q+2+odd


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for odd in (False, True):
        tests = 0
        for i in range(int(odd), 4):
            for j in range(4):
                for left, right in product(shapes(i), shapes(j)):
                    replay(left, right, odd)
                    tests += 1
        print("odd" if odd else "even", tests)
