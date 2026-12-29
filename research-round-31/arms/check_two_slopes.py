"""The two slopes of a pendant path. Python 3.12, standard library."""

from functools import cache
from itertools import combinations, product


def admissible(word):
    if not word or word[0] not in "DU":
        return False
    c, d, u, l = (word.count(letter) for letter in "CDUL")
    return abs(c - d) <= 2 and abs(l - u) <= 2 and -2 <= c + d + l - u <= 3


@cache
def extend(word, occupied, space):
    """Read the child's word. The unread suffix may start with any letter."""
    if space < 0:
        return frozenset()
    out = set()
    if not word:
        out.add(("", occupied))
    if word and occupied == (word[0] != "U"):
        emit = {"C": "L", "D": "U", "U": "", "L": ""}[word[0]]
        for v, bit in extend(word[1:], 1 - occupied, space - len(emit)):
            out.add((emit + v, bit))
    emit = "D" if occupied else "C"
    for v, bit in extend(word, 1 - occupied, space - 1):
        out.add((emit + v, bit))
    return frozenset(out)


def forward(nodes):
    graph = {}
    for (w, b) in nodes:
        graph[w, b] = {(v, t) for v, t in extend(w, 1, 6)
                       if (v, t) in nodes and not b * t}
    return graph


def backward(nodes):
    """Fix the parent's word. Interleave every possible number of ordinary jumps."""
    graph = {node: set() for node in nodes}
    for v, t in nodes:
        # Each U or L also consumes space in the child's word.
        for extra in range(7 - v.count("U") - v.count("L")):
            size = len(v) + extra
            if size % 2 == t:
                continue
            for fixed in combinations(range(size), len(v)):
                moves = dict(zip(fixed, v, strict=True))
                # Even positions consume the peg, odd positions create it.
                if any((i % 2 == 1) != (letter == "C")
                       for i, letter in moves.items()):
                    continue
                pieces = []
                for i in range(size):
                    if i not in moves:
                        pieces.append("U" if i % 2 else "L")
                    elif moves[i] == "U":
                        pieces.append("D")
                    elif moves[i] == "L":
                        pieces.append("C")
                w = "".join(pieces)
                for b in range(2 - t):
                    if (w, b) in graph:
                        graph[w, b].add((v, t))
    return graph


def main():
    words = ("".join(row) for width in range(1, 7)
             for row in product("CDUL", repeat=width))
    nodes = set(product(filter(admissible, words), range(2)))
    a = forward(nodes)
    assert a == backward(nodes)
    for i in range(6):
        print(i, len(a), sum(map(len, a.values())))
        if i < 5:
            alive = set().union(*a.values()) & {node for node in a if a[node]}
            a = {node: a[node] & alive for node in alive}

    def tag(pair):
        return pair[0] + str(pair[1])

    rows = {tag(key): sorted(map(tag, value)) for key, value in a.items()}
    assert rows == {
        "D0": ["U0", "UC1"], "D1": ["U0"], "U0": ["D1", "DD0"],
        "UL0": ["D0"], "DUC1": ["UL0"], "UD0": ["DU0", "DUC1"],
        "DU0": ["U1", "UD0"],
        "DD0": ["UCU0"], "DL0": ["UC0"], "DL1": ["UC0"],
        "U1": ["DD0"], "UC0": ["DL0"], "UC1": ["DL0"],
        "UCU0": ["DL1"],
    }
    # All simple directed cycles up to cyclic permutation, represented from
    # their lexicographically least node. The increment is C_here + D_next.
    loops = set()

    def visit(path, cost):
        first, last = path[0], path[-1]
        for nxt in rows[last]:
            total = cost + last.count("C") + nxt.count("D")
            if nxt == first:
                loops.add((path, total))
            elif nxt > first and nxt not in path:
                visit(path + (nxt,), total)

    for state in rows:
        visit((state,), 0)
    assert loops == {(("D1", "U0"), 1), (("DU0", "UD0"), 2),
                     (("DL0", "UC0"), 2)}
    print("transitions checked")


if __name__ == "__main__":
    main()
