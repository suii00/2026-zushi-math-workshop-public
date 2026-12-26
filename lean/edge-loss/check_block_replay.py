"""Literal upper-bound plays for all joins with up to four leaves."""

from itertools import product


def expressions(n):
    if n == 1:
        yield "T"
        yield "Q"
    for i in range(1, n):
        yield from product((False, True), expressions(i), expressions(n - i))


def replay(tree, word):
    edges = set()
    pegs = set()

    def add(i, j):
        edges.add(frozenset((i, j)))

    def build(t):
        if t == "P":
            links = [(0, 1), (1, 2), (2, 3), (3, 4), (1, 5), (5, 6), (6, 7)]
            sub = []
        elif t == "T":
            links = [(0, 1)]
            sub = ["P"] * 3
        else:
            links = [(0, 1), (1, 2), (2, 3), (1, 4)]
            if t == "Q" or t[0]:
                links.append((3, 4))
            sub = [] if t == "Q" else t[1:]
        root = len(pegs)
        for i, j in links:
            add(root+i, root+j)
            pegs.update((root+i, root+j))
        children = [build(child) for child in sub]
        for child in children:
            add(root + (1 if t == "T" else 3), child[0])
        return root, t, children

    def moves(node, w):
        # Split a component play into internal jumps and single-letter
        # events. A child event is consumed at the parent's matching jump.
        x, t, children = node
        if t == "P":
            plays = {
                "D": ["D", (2,1,0), (4,3,2), (6,5,1), (2,1,5)],
                "U": ["U", (3,2,1), (5,1,0), (7,6,5)],
                "DC": ["D", (2,1,0), (4,3,2), (6,5,1), (0,1,5), "C"],
                "UC": ["U", (3,2,1), (5,1,2), (7,6,5), "C"],
            }
            for step in plays[w]:
                yield step if isinstance(step, str) else tuple(x+i for i in step)
            return
        y, z, v, h = range(x+1, x+5)
        if t == "T":
            a, b, c = (n[0] for n in children)
            if w == "D":
                yield "D"
                yield a, y, x
                yield b+1, b, y
                yield from inside(children[0], "DC")
                yield c, y, a
            else:
                yield "U"
                yield "C"
                yield a+1, a, y
                yield from inside(children[0], "UC")
                yield x, y, a
                yield b+1, b, y
                yield c, y, x
            yield from inside(children[1], "U")
            yield from inside(children[2], "D")
            return
        if children:
            a, b = (n[0] for n in children)
        if w == "D":
            yield "D"
            yield z, y, x
            if not children:
                yield h, v, z
            else:
                yield a, v, z
                yield b+1, b, v
                yield z, v, b
                yield from inside(children[0], "D")
                yield from inside(children[1], "UC")
        else:
            yield "U"
            yield "C"
            yield v, z, y
            yield h, y, z
            if children:
                yield a+1, a, v
                yield b, v, a
                yield from inside(children[0], "UC")
                yield from inside(children[1], "D")

    def inside(node, w):
        yield from (step for step in moves(node, w) if not isinstance(step, str))

    node = build(tree)
    n = len(pegs)
    actual = ""
    paid = 0
    for step in moves(node, word):
        paid += step != "C"
        if isinstance(step, str):
            actual += step
            if step == "C":
                assert 0 not in pegs
                pegs.add(0)
            else:
                pegs.remove(0)
                if step == "U":
                    pegs.remove(1)
        else:
            i, j, k = step
            assert len(set(step)) == 3
            assert frozenset((i, j)) in edges and frozenset((j, k)) in edges
            assert i in pegs and j in pegs and k not in pegs
            pegs.difference_update((i, j))
            pegs.add(k)

    def leaves(t, seed):
        if isinstance(t, str):
            return int(t == seed)
        return leaves(t[1], seed) + leaves(t[2], seed)

    r, s = leaves(tree, "T"), leaves(tree, "Q")
    assert actual == word and n == 31*r + 10*s - 5
    assert paid == 18*r + 6*s - 3 and len(pegs) == n - paid
    assert 0 in pegs and not any(e <= pegs for e in edges)
    return n


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    tests = [replay(t, w) for i in range(1, 5)
             for t in expressions(i) for w in ("D", "UC")]
    print("plays", len(tests), "largest", max(tests))
