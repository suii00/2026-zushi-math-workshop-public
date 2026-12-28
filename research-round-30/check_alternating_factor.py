"""Problem 13. Write out legal jumps, then replay them from a full board."""
from itertools import product


def edge(u, v):
    return min(u, v), max(u, v)


def block(size, start, repeats=False):
    """The walk visits i[j], b[j], i[j+1] at its j-th step."""
    i = list(range(start, start + 2 * size, 2))
    b = list(range(start + 1, start + 2 * size, 2))
    if repeats:
        assert size >= 4
        i[2] = i[0]
    return i, b


def rotate(row, j):
    return row[j:] + row[:j]


def start_block(i, b, root, double):
    if root in i:
        j = i.index(root)
    else:
        j = b.index(root)
    i, b = rotate(i, j), rotate(b, j)
    k = len(i)
    if double:
        return [(root, b[0] if root == i[0] else i[0])] + backward(i, b, 1)
    if root == i[0]:
        return [(root,)] + [(i[(j + 1) % k], b[j], i[j]) for j in range(k)]
    return [(root,), (b[1], i[1], b[0]), (i[0], b[0], i[1])] + backward(i, b, 2)


def backward(i, b, last):
    return [(i[j], b[j], i[(j + 1) % len(i)]) for j in range(len(i)-1, last-1, -1)]


def append_block(script, parent, child, i, b, targets, holes):
    k = len(i)
    if child in b:
        j = b.index(child)
        i, b = rotate(i, j), rotate(b, j)
        # The first occurrence of the parent empties it.
        t = next(t for t, move in enumerate(script) if parent in move)
        extra = [(i[0], b[0], parent), (b[1], i[1], b[0]), (parent, b[0], i[1])]
        return script[:t+1] + extra + backward(i, b, 2) + script[t+1:]

    j = i.index(child)
    i, b = rotate(i, j), rotate(b, j)
    assert parent not in targets
    for t, move in enumerate(script):
        if len(move) != 3:
            continue
        a, x, z = move
        if x == parent:
            extra = [(i[0], x, z), (i[1], b[0], i[0]),
                     (b[-1], i[0], x), (a, x, i[0])]
            extra += [(i[u+1], b[u], i[u]) for u in range(1, k-1)]
            return script[:t] + extra + script[t+1:]

    hole, peg = holes[parent]
    return script + [(b[0], i[0], parent)] + backward(i, b, 1) + [(peg, parent, hole)]


def replay(blocks, bridges, script, root, double):
    """Check the moves and the inductive invariant independently of their generation."""
    vertices, targets, edges = set(), set(), set()
    for i, b in blocks:
        assert vertices.isdisjoint(i + b)
        vertices.update(i + b)
        targets.update(i)
        for u, x, v in zip(i, b, i[1:] + i[:1]):
            assert u != v
            edges.update([edge(u, x), edge(v, x)])
    edges.update(edge(u, v) for u, v in bridges)
    assert all(u not in targets or v not in targets for u, v in edges)
    pegs = vertices.copy()
    touched = set()
    middle = set()
    for t, move in enumerate(script):
        if t == 0:
            assert len(move) == 1 + double and move[0] == root
            if double:
                assert edge(*move) in edges
            pegs.difference_update(move)
            touched.update(move)
            continue
        a, x, z = move
        assert len(set(move)) == 3
        assert edge(a, x) in edges and edge(x, z) in edges
        assert a in pegs and x in pegs and z in vertices - pegs
        pegs.remove(a)
        pegs.remove(x)
        pegs.add(z)
        touched.update([a, x])
        middle.add(x)
    assert pegs <= targets and vertices == touched
    assert len(script) == len(vertices) - len(targets) + len(blocks) - double
    holes = {}
    for i, b in blocks:
        lost = set(i) - pegs
        assert len(lost) == 1
        missing = set(b) - middle
        assert len(missing) <= 1
        for x in missing:
            j = b.index(x)
            adjacent = {i[j], i[(j + 1) % len(i)]}
            assert lost < adjacent
            holes[x] = next(iter(lost)), next(iter(adjacent - lost))
    return targets, holes


def check(blocks, bridges, root, double):
    script = start_block(*blocks[0], root, double)
    for j in range(1, len(blocks)+1):
        targets, holes = replay(blocks[:j], bridges[:j-1], script, root, double)
        if j < len(blocks):
            script = append_block(script, *bridges[j-1], *blocks[j], targets, holes)


def links(block1, block2):
    i, b = block1
    u, v = block2
    return [(x, y) for x in i+b for y in u+v if x in b or y in v]


def all_starts(blocks, bridges):
    i, b = blocks[0]
    for root in sorted(set(i+b)):
        for double in (False, True):
            check(blocks, bridges, root, double)
    return 2 * len(set(i+b))


def main():
    pairs = 0
    for s, t in product(range(2, 5), repeat=2):
        a, b = block(s, 0), block(t, 8)
        for link in links(a, b):
            pairs += all_starts([a, b], [link])

    triples = 0
    a, b, c = [block(2, 4*j) for j in range(3)]
    for parent in (a, b):
        for first, second in product(links(a, b), links(parent, c)):
            triples += all_starts([a, b, c], [first, second])

    # Multiple children at the same vertex, followed by a long chain.
    stress = 0
    for repeats in (False, True):
        blocks = [block(4 + j % 5, j*16, repeats) for j in range(24)]
        bridges = []
        for j in range(1, len(blocks)):
            parent = 0 if j < 9 else j-1
            x = blocks[parent][1][0] if j < 9 or j % 3 else blocks[parent][0][1]
            y = blocks[j][0 if j < 9 or j % 3 == 1 else 1][0]
            bridges.append((x, y))
        stress += all_starts(blocks, bridges)
    print("two cycles", pairs)
    print("three squares", triples)
    print("long trees", stress)


if __name__ == "__main__":
    main()
