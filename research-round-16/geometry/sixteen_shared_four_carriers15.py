"""Replay the two-triple, two-supported-carrier exclusion from the original coordinates."""
import argparse
from array import array
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from audit_low_usefulness import LINES, OLD, ON, RICH, bits
from mixed_axis_sweep15 import event
from sixteen_five_outer15 import deletion_orbits
from sixteen_five_three_axes15 import affine_order
from sixteen_five_triangle15 import at
from sixteen_general_bound15 import deletion_rows


def geometry(stream):
    deletions = list(deletion_orbits())
    assert len(deletions) == 6783 and len(LINES) == 153
    assert [array(k).itemsize for k in ('q', 'I', 'b', 'h', 'H')] == [8, 4, 1, 2, 2]
    blocks = [OLD, LINES, (at(i, j) or (0, 0, 0) for i in range(len(LINES)) for j in range(len(LINES)))]
    for block in blocks:
        array('q', (n for v in block for n in v)).tofile(stream)
    array('I', (bits(d) for d in deletions)).tofile(stream)
    for d in deletions:
        rows = deletion_rows(d)[1]
        array('b', (rows[i][1] if i in rows else 100 for i in range(len(LINES)))).tofile(stream)
    steps, indices, widths = [], [], []
    for axis in LINES:
        events = [event(axis, line) for line in LINES]
        index = {t: 2*j+1 for j, t in enumerate(sorted({t for t, _ in events if t is not None}))}
        steps.extend(s for _, s in events)
        indices.extend(index.get(t, -1) for t, _ in events)
        widths.append(2*len(index)+1)
    array('b', steps).tofile(stream)
    array('h', indices).tofile(stream)
    array('H', widths).tofile(stream)
    array('H', (int(i in RICH) for i in range(len(LINES)))).tofile(stream)
    array('I', (bits(points) for points in ON)).tofile(stream)
    array('I', (bits(points[:rank]) for points in ON for rank in range(6))).tofile(stream)
    array('H', (sum(affine_order(OLD[k]) < affine_order(p) for k in ON[i]) if (p := at(i, j)) else 0
                for i in range(len(LINES)) for j in range(len(LINES)))).tofile(stream)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--rich-only', action='store_true', help='run the shorter eighteen-rich-carrier subcase')
    args = parser.parse_args()
    with TemporaryDirectory(prefix='zushi-two-carriers-') as directory:
        root = Path(directory)
        data, program = root/'geometry.bin', root/'check'
        with data.open('wb') as stream:
            geometry(stream)
        subprocess.run(['c++', '-O3', '-std=c++17', str(Path(__file__).resolve().with_name('shared_four_carriers15.cpp')),
                        '-o', str(program)], check=True)
        subprocess.run([str(program), str(data), '2' if args.rich_only else '0'], check=True)


if __name__ == '__main__':
    main()
