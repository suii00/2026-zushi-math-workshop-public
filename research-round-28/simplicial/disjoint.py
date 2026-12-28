"""Five-heap path counterexamples, independent masks without a height cap."""

from pathlib import Path
import runpy


def three():
    g = runpy.run_path(str(Path(__file__).with_name('residues.py')))['grundy'](1024)
    assert g[6][12] == 17 and g[6][22] == 27
    assert 608 not in g[130] and g[608][737] == 130
    print('inverse for 17 in row 6', g[6].index(17))
    print('inverse for 130 in row 608', g[608].index(130))


def first(mask):
    return (mask+1) & ~mask


def paths():
    # Column states carry the union of P-centres over all smaller x.
    # Row states do the same for smaller y. Bits are arbitrary-precision.
    targets = {(130, 608), (4864, 9472)}
    height = 1+max(x for x, _ in targets)
    width = 1+max(y for _, y in targets)
    cols = [(0, 0, 0, 0)]*width
    for x in range(height):
        r0 = r1 = r2 = r3 = 0
        for y in range(width):
            c0, c1, c2, c3 = cols[y]
            p0 = 1 << (x ^ y)
            p1 = first(c1 | r1 | r0 | -p0)
            p2 = first(c2 | r2 | c0 | -p0)
            p3 = first(c3 | r3 | c1 | r2 | -p1 | -p2)
            if (x, y) in targets:
                if x == 130:
                    assert p1 == 1 << 737 and p2 == 0
                else:
                    assert p1 == p2 == 0 and p3 == 1 << 12976
                print('x y inverse inverse centre', x, y,
                      p1.bit_length()-1, p2.bit_length()-1, p3.bit_length()-1,
                      flush=True)
            cols[y] = c0 | p0, c1 | p1, c2 | p2, c3 | p3
            r0 |= p0
            r1 |= p1
            r2 |= p2
            r3 |= p3


if __name__ == '__main__':
    three()
    paths()
