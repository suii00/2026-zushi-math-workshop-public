"""Two three-new sides of an exterior triangle, with transverse hard two-new supports."""
from array import array
from collections import Counter
from functools import cache, reduce
from itertools import combinations
from operator import or_
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

from audit_low_usefulness import LINES, OLD, ON, RICH, bits, meet, population, side
from mixed_axis_sweep15 import may_pass
from seven_general15 import possible_pivots
from sixteen_five_old_axis15 import incident, possible_finish
from sixteen_five_outer15 import OLD_JOIN, deletion_orbits, pivot_profile
from sixteen_five_three_axes15 import three_masks
from sixteen_five_triangle15 import at, rich_on, sparse


@cache
def arm_options(i, common):
    groups = {}
    for j in RICH:
        if j != i:
            point = at(i, j)
            if point is not None and point != common:
                groups.setdefault(point, []).append(j)
    return [(None, ())] + [(p, group) for p, lines in groups.items()
                          for k in range(1, len(lines)+1) for group in combinations(lines, k)]


def open_triangles():
    for a, b in combinations(range(len(LINES)), 2):
        common = at(a, b)
        if common is None:
            continue
        pool = sorted(rich_on(common) - {a, b})
        at_common = [group for k in range(len(pool)+1) for group in combinations(pool, k)]
        for x, first in arm_options(a, common):
            for y, second in arm_options(b, common):
                if set(first) & set(second):
                    continue
                if x and any(not side(LINES[i], x) for i in second):
                    continue
                if y and any(not side(LINES[i], y) for i in first):
                    continue
                for at_hub in at_common:
                    arms = tuple(sorted((*at_hub, *first, *second)))
                    if 2 <= len(arms) <= 6:
                        yield a, b, common, x, y, arms


def profiles(directory, deletions):
    assert array('I').itemsize == 4 and len(deletions) == 6783 and len(LINES) == 153
    with (directory/'profiles.bin').open('wb') as pf, (directory/'axes.bin').open('wb') as af:
        for dead in deletions:
            h, rows, pairs, axes = pivot_profile(dead)
            triples = three_masks(h, rows)
            unions = [reduce(or_, triples[i], 0) if i in triples else 0xffffffff for i in range(len(LINES))]
            assert all(m == 0xffffffff or population(m) <= 2 for m in unions)
            array('I', [h, *unions, *(pairs.get(i, 0) for i in range(len(LINES)))]).tofile(pf)
            allowed = []
            for i, order in enumerate(ON):
                value = 0
                if i in rows:
                    possibilities = [0, *axes.get(i, ())]
                    for slot in range(1 << len(order)):
                        m = bits(p for k, p in enumerate(order) if slot & (1 << k))
                        if any(not m & ~option for option in possibilities):
                            value |= 1 << slot
                allowed.append(value)
            array('I', allowed).tofile(af)
    with (directory/'incidence.bin').open('wb') as out:
        out.write(bytes(OLD_JOIN.get(frozenset((a, b)), 255) for a in range(21) for b in range(21)))
        out.write(bytes(int(meet(a, b) is not None) for a in LINES for b in LINES))
        out.write(bytes((1 << pts.index(p)) if p in pts else 0 for pts in ON for p in range(21)))


@cache
def located_profile(dead):
    h, rows, _, axes = pivot_profile(dead)
    return h, rows, axes, tuple(p for i, p in enumerate(OLD) if i not in dead)


@cache
def axial(active, axis, hubs):
    if axis in active or any(not side(LINES[axis], p) for p in hubs):
        return ()
    hits = {at(axis, i) for i in active}
    if None in hits or len(hits) > 5:
        return ()
    return tuple(sorted(hits))


def verify(dead, left, axis, template, counts):
    a, b, common, x, y, arms = template
    hubs = tuple(p for p in (common, x, y) if p is not None)
    free = tuple(i for i, v in ((a, x), (b, y)) if v is None)
    active = a, b, *arms
    h, rows, axes, old = located_profile(dead)
    if axis == 255:
        assert len(hubs) == 3
        counts['sparse', len(arms)] += 1
        assert not sparse(h, rows, hubs, (a, b), None), (dead, active, hubs)
        candidates = incident(left)
    else:
        candidates = (axis,)
    for l in candidates:
        if l not in rows or (left and not any(not left & ~m for m in axes.get(l, ()))):
            continue
        hits = axial(active, l, hubs)
        if not hits:
            continue
        k, fixed = 5 - len(hits), hubs + hits
        moving = free + (l,) * k
        if any(sum(not side(LINES[i], p) for p in fixed) + free.count(i) != 2 + (i in (a, b)) for i in active):
            continue
        counts['layouts', len(arms), len(free), k] += 1
        todo = h
        for i in (*active, l):
            todo &= ~possible_pivots(old, fixed, moving, i, h & bits(rows[i][0]), rows[i][1])
        if not todo:
            counts['located', len(arms), len(free), k] += 1
            if len(free) == 2 and not k:
                assert not may_pass(old+fixed, LINES[free[0]], 1, LINES[free[1]])
            else:
                assert not possible_finish(old, fixed, free, k, l), (dead, active, fixed, free, k)


def main():
    deletions = list(deletion_orbits())
    shapes, stages = Counter(), Counter()
    with TemporaryDirectory(prefix='zushi-two-triples-') as temporary:
        directory = Path(temporary)
        profiles(directory, deletions)
        with (directory/'templates.bin').open('wb') as out:
            for a, b, _, x, y, arms in open_triangles():
                shapes[len(arms), (x is None) + (y is None)] += 1
                out.write(bytes([a, b, len(arms), *arms, *([255] * (6-len(arms)))]))
        subprocess.run(['c++', '-O3', '-std=c++17', str(Path(__file__).resolve().with_name('five_open_filter15.cpp')),
                        '-o', str(directory/'filter')], check=True)
        subprocess.run([str(directory/'filter')], cwd=directory, check=True)
        records = struct.iter_unpack('=IIII', (directory/'coarse.bin').read_bytes())
        record = next(records, None)
        for index, template in enumerate(open_triangles()):
            if record is None:
                break
            while record and index == record[0]:
                _, deletion, left, axis = record
                verify(deletions[deletion], left, axis, template, stages)
                record = next(records, None)
        assert record is None
    print('geometric templates by transverse arms and free exterior points', sorted(shapes.items()))
    print('located geometry stages', sorted(stages.items()))


if __name__ == '__main__':
    main()
