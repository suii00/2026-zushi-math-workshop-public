"""Replay the three concrete plays used for the two-branch construction."""
from itertools import product

from check_mixed_boundary import LONG, SHORT, SIX, SQUARE, STEM


def trees(n):
    if n == 1:
        yield from range(6)  # 0..4 for the five trees, 5 for the square
    for j in range(1, n):
        yield from product((False, True), trees(j), trees(n-j))


def replay(tree, word):
    edges, pegs = set(), set()

    def build(t):
        if t in ("short", "long"):
            links, children, m = (SHORT, [], 1) if t == "short" else (LONG, [], 4)
        elif isinstance(t, tuple):
            links, children, m = SQUARE if t[0] else STEM, t[1:], 3
        elif t <= 3:
            links, children, m = [(0, 1)], ["short"]*t + ["long"]*(3-t), 3
        else:
            links, children, m = SIX if t == 4 else SQUARE, [], 3
        x = len(pegs)
        for i, j in links:
            pegs.update((x+i, x+j))
            edges.add(frozenset((x+i, x+j)))
        nodes = []
        for child in children:
            node, cost = build(child)
            nodes.append(node)
            m += cost
            edges.add(frozenset((x+(1 if len(children) == 3 else 3), node[0])))
        return (x, t, nodes), m

    def moves(node, w):
        x, t, sub = node
        y, z, v, h, last = range(x+1, x+6)
        if t in ("short", "long"):
            yield w[0]
            if t == "short":
                if w == "D":
                    yield z, y, x
            else:
                internal = {"D": [(2,1,0), (4,3,2), (6,5,1), (2,1,5)],
                            "U": [(3,2,1), (5,1,0), (7,6,5)],
                            "UC": [(3,2,1), (5,1,2), (7,6,5)]}
                for step in internal[w]:
                    yield tuple(x+i for i in step)
            if w == "UC":
                yield "C"
            return
        if len(sub) == 3:
            a, b, c = (s[0] for s in sub)
            if w == "UC":
                yield "U"
                yield "C"
                yield a+1, a, y
                yield from inner(sub[0], "UC")
                yield x, y, a
                yield b+1, b, y
                yield c, y, x
                yield from inner(sub[1], "U")
                yield from inner(sub[2], "D")
                return
            if w == "D":
                yield "D"
                yield a, y, x
            else:
                yield b+1, b, y
                yield from inner(sub[1], "UC")
                yield a, y, b
            yield c+1, c, y
            yield from inner(sub[2], "UC")
            if w == "D":
                yield b, y, c
                yield from inner(sub[1], "D")
            else:
                yield x, y, c
                yield "C"
            yield from inner(sub[0], "D")
            return
        if t == 4:
            yield from {"D": ["D", (v,y,x), (last,h,v)],
                        "UC": ["U", (h,v,y), (z,y,v), "C"],
                        "C": [(v,h,last), (x,y,v), "C"]}[w]
            return
        if w == "D":
            yield "D"
            yield z, y, x
            if not sub:
                yield h, v, z
            else:
                a, b = (s[0] for s in sub)
                yield a, v, z
                yield b+1, b, v
                yield from inner(sub[1], "UC", 1)
                yield z, v, b
                yield from inner(sub[1], "UC", 2)
                yield from inner(sub[0], "D")
        else:
            if w == "UC":
                yield "U"
                yield "C"
            yield v, z, y
            yield (x if w == "C" else h), y, z
            if w == "C":
                yield "C"
            if sub:
                a, b = (s[0] for s in sub)
                yield a+1, a, v
                yield from inner(sub[0], "UC", 1)
                yield b, v, a
                yield from inner(sub[0], "UC", 2)
                yield from inner(sub[1], "D")

    def inner(node, w, position=None):
        # Synchronize the child jump by jump. For UC the parent can
        # supply C before or after some of the internal moves.
        letters = ""
        for step in moves(node, w):
            if isinstance(step, str):
                letters += step
            else:
                assert letters
                if position is None or len(letters) == position:
                    yield step
        assert letters == w

    node, cost = build(tree)
    n = len(pegs)
    if word == "C":
        pegs.remove(5 if tree == 4 else 1)
    actual = ""
    paid = 0
    for step in moves(node, word):
        if step == "C":
            assert 0 not in pegs
            pegs.add(0)
            actual += step
            continue
        paid += 1
        if isinstance(step, str):
            actual += step
            pegs.remove(0)
            if step == "U":
                pegs.remove(1)
        else:
            i, j, k = step
            assert len(set(step)) == 3
            assert frozenset((i, j)) in edges and frozenset((j, k)) in edges
            assert i in pegs and j in pegs and k not in pegs, (tree, word, step, pegs)
            pegs.difference_update((i, j))
            pegs.add(k)
    assert actual == word and paid == cost-(word == "C")
    assert len(pegs) == n-paid and 0 in pegs and not any(e <= pegs for e in edges)
    return n


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    checks = [replay(t, w) for n in range(1, 5) for t in trees(n) for w in ("D", "UC", "C")]
    print("plays", len(checks), "largest", max(checks))
