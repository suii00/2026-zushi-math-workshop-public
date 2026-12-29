"""Replay explicit extremal plays, independently of both profile checkers."""
from itertools import product


class Board:
    def __init__(self):
        self.neighbors = []
        self.target = set()
        self.extra = 0

    def new(self, in_target):
        v = len(self.neighbors)
        self.neighbors.append(set())
        if in_target:
            self.target.add(v)
        return v

    def join(self, *path):
        for a, b in zip(path, path[1:]):
            assert a != b and a not in self.neighbors[b]
            self.neighbors[a].add(b)
            self.neighbors[b].add(a)

    def node(self, tree, parent=None):
        form, *children = tree
        x = self.new(True)
        y = self.new(False)
        self.join(x, y)
        if parent is not None:
            self.join(parent, x)
        if form == "E":
            assert len(children) == 8
            self.extra += 1
            arms = []
            for i in range(4):
                a, w = self.new(True), self.new(False)
                self.join(y, a, w)
                left, right = [self.node(ch, w) for ch in children[2*i:2*i+2]]
                arms.append(Node("pair", a, w, (w, w), (left, right)))
            return Node("E", x, y, (), arms)
        assert form in "QBOR"
        h, z, w = self.new(True), self.new(True), self.new(False)
        self.join(h, y, z, w)
        if form in "QB":
            self.join(w, h)
        if form == "R":
            assert parent is not None
            self.join(parent, h)
        assert len(children) == (0 if form == "Q" else 2)
        return Node("five", x, y, (h, z, w), [self.node(ch, w) for ch in children])

    def play(self, node, word):
        x, y = node.x, node.y
        n = len(self.neighbors)
        assert n % 5 == 0 and len(self.target) == 3*n//5 - self.extra
        assert all(self.target.isdisjoint(self.neighbors[t]) for t in self.target)
        pegs = set(range(n))
        read = ""
        cost = 0
        for move in node.build(word):
            cost += move != "C"
            if isinstance(move, str):
                read += move
                if move == "C":
                    assert x not in pegs
                    pegs.add(x)
                else:
                    assert move in ("U", "D")
                    pegs.remove(x)
                    if move == "U":
                        assert y in self.neighbors[x]
                        pegs.remove(y)
            else:
                a, b, c = move
                assert len({a, b, c}) == 3
                assert {a, c} <= self.neighbors[b]
                assert c not in pegs
                pegs.remove(a)
                pegs.remove(b)
                pegs.add(c)
        assert read == word
        assert x in pegs and pegs <= self.target
        assert cost == n - len(self.target) + n//5


class Node:
    def __init__(self, form, x, y, rest, children):
        self.form, self.x, self.y = form, x, y
        self.rest, self.children = rest, children

    def build(self, word):
        x, y = self.x, self.y
        internal = []
        out = []

        def start(*words):
            assert len(words) == len(self.children)
            internal.extend(iter(ch.build(s)) for ch, s in zip(self.children, words))

        def synchronize(jump, *events):
            for i, letter in events:
                for move in internal[i]:
                    if isinstance(move, str):
                        assert move == letter
                        break
                    out.append(move)
                else:
                    raise AssertionError("Missing event")
            out.append(jump)

        out.append(word[0])
        if self.form == "E":
            (a, b, c, d), (p, q, r, s) = [[getattr(ch, k) for ch in self.children]
                                          for k in ("x", "y")]
            if word == "D":
                start("DL", "UC", "D", "U")
                synchronize((a, y, x), (0, "D"))
                synchronize((q, b, y), (1, "U"))
                synchronize((c, y, b), (2, "D"), (1, "C"))
                synchronize((s, d, y), (3, "U"))
                synchronize((y, a, p), (0, "L"))
            else:
                start("D", word, "UC", "D")
                synchronize((q, b, y), (1, "U"))
                if word == "U":
                    synchronize((a, y, x), (0, "D"))
                else:
                    synchronize((a, y, b), (0, "D"), (1, "C"))
                synchronize((r, c, y), (2, "U"))
                synchronize((d, y, c), (3, "D"), (2, "C"))
        else:
            pair = self.form == "pair"
            if pair:
                z, w = x, y
            else:
                h, z, w = self.rest
                if word == "D":
                    out.append((z, y, x))
                else:
                    out.append((w, z, y))
            if not self.children:
                if word == "D":
                    out.append((h, w, z))
            else:
                c, d = self.children
                if word[0] == "D":
                    start("D", "D" if word == "DL" else "UC")
                    synchronize((c.x, w, z), (0, "D"))
                    if word == "DL":
                        out.append("L")
                        synchronize((d.x, w, z), (1, "D"))
                    else:
                        synchronize((d.y, d.x, w), (1, "U"))
                        synchronize((z, w, d.x), (1, "C"))
                else:
                    start("UC", "D")
                    synchronize((c.y, c.x, w), (0, "U"))
                    synchronize((d.x, w, c.x), (1, "D"), (0, "C"))
            if not pair and word != "D":
                out.append((h, y, x if word == "U" else z))
        if word == "UC":
            out.append("C")
        for sequence in internal:
            for move in sequence:
                assert not isinstance(move, str)
                out.append(move)
        return out


def examples():
    q = ("Q",)
    e = ("E",) + (q,)*8
    yield q
    for form in "BO":
        for children in product([q, e] + [(f, q, q) for f in "BOR"], repeat=2):
            yield (form, *children)
    yield e
    for i, f in product(range(8), "EORB"):
        arms = [q]*8
        arms[i] = e if f == "E" else (f, q, q)
        yield ("E", *arms)
    yield ("E",) + (("R", e, ("B", q, e)),)*8


if __name__ == "__main__":
    cases = largest = 0
    for t in examples():
        board = Board()
        root = board.node(t)
        for word in ("D", "U", "UC"):
            board.play(root, word)
            cases += 1
            largest = max(largest, len(board.neighbors))
    print("plays", cases, "max_order", largest)
