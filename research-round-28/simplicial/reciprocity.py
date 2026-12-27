"""Auxiliary Nim and five-heap path checks. Python 3.12, no size cap on the centre."""

from pathlib import Path
import runpy


def three():
    direct = runpy.run_path(str(Path(__file__).with_name('residues.py')))['grundy']
    n = 512
    g = direct(2*n)
    count = strict = mutual = 0
    examples = []
    for y in range(n):
        for x in range(n):
            b = g[x][y]-1
            assert x <= g[b][y]-1
            c = g[b][y]-1
            count += 1
            if x == c:
                mutual += 1
                l = (x+1) & -(x+1)
                assert (b+1) & -(b+1) == l
                assert not (y & l) and (x ^ b) == y-y % l
                if b > x ^ y:
                    strict += 1
                    if x < b:
                        examples.append((x, y, b))
    for y in range(n):
        for z in range(n):
            if z & y == z:
                assert z not in g[y]
    assert examples == [(403, 81, 451), (293, 161, 389)]
    print('triples, mutual, strict', count, mutual, strict)
    print('examples', *examples)


def first(mask):
    return (mask+1) & ~mask


def paths():
    # Bit c represents a central heap c. The four lower masks use
    # the triple of heaps x,c,y, plus subsets of the two separating ones.
    expected = {(3200, 5249): (6148, 6161),
                (3200, 5253): (6150, 6153),
                (3202, 5266): (6161, 6161)}
    blockers = {(3195, 5249): 6147, (3161, 5253): 6149, (3202, 5261): 6160}
    height = max(x for x, y in expected)+1
    width = max(y for x, y in expected)+1
    cols = [(0, 0, 0, 0, 0)]*width
    for x in range(height):
        r0 = r1 = r2 = r3 = r4 = 0
        for y in range(width):
            c0, c1, c2, c3, c4 = cols[y]
            p0 = 1 << (x ^ y)
            p1 = first(c1 | r1 | r0 | -p0)
            p2 = first(c2 | r2 | c0 | -p0)
            p3 = first(c3 | r3 | c1 | r2 | -p1 | -p2)
            p4 = first(c4 | r4 | c0 | r0 | p0)
            if (x, y) in expected:
                g, w = expected[x, y]
                assert p4 == 1 << g
                assert not (p1 | p2) and p3 == 1 << w
                print('x y xor G W', x, y, x ^ y, g, w)
            if (x, y) in blockers:
                assert p3 == 1 << blockers[x, y]
            cols[y] = c0 | p0, c1 | p1, c2 | p2, c3 | p3, c4 | p4
            r0 |= p0
            r1 |= p1
            r2 |= p2
            r3 |= p3
            r4 |= p4


if __name__ == '__main__':
    three()
    paths()
