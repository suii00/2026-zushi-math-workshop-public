"""Necessary balance conditions for k points on one carrier and one on each of up to two others."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

from audit_low_usefulness import cross, side


def affine_anchor(line):
    a, b, c = line
    if b:
        return (0, -c if b > 0 else c, abs(b))
    return (-c if a > 0 else c, 0, abs(a))


@lru_cache(maxsize=32768)
def event(carrier, line):
    """A fixed side or a crossing coordinate and its sign after the crossing."""
    a, b, _ = carrier
    hit = cross(carrier, line)
    if hit is None or not hit[2]:
        return None, side(line, affine_anchor(carrier))
    u, v, _ = line
    slope = (u * b - v * a) * b if b else v
    assert slope
    return Fraction(hit[0 if b else 1], hit[2]), (slope > 0) - (slope < 0)


def sides_by_cell(cut, sign, indices, mask):
    if cut is None:
        return {sign: mask}
    index = indices[cut]
    left = (1 << index) - 1
    at = 1 << index
    return {-sign: left, 0: at, sign: mask ^ (left | at)}


def product_regions(first, first_width, second, repeat):
    # The bit indexed by i + first_width*j represents one pair of cells.
    # Each sign on the second carrier occupies a contiguous range of cells.
    scores = defaultdict(int)
    for b, bm in second.items():
        if bm:
            low = (bm & -bm).bit_length() - 1
            high = bm.bit_length()
            band = (1 << (first_width * high)) - (1 << (first_width * low))
            for a, am in first.items():
                scores[a + b] |= band & (am * repeat)
    return scores


def may_pass(points, axis, count, moving, second=None, minimum=3):
    """Check all determined base lines simultaneously for every possible placement.

    Bits index the open intervals and singleton cuts on the one-point carrier,
    or the Cartesian product of two such partitions.
    At each axis cut the state records which of those bits are still possible
    for each cumulative number of points placed on the axis.
    """
    lines = {cross(p, q) for p, q in combinations(points, 2)}
    if count >= 2:
        lines.add(axis)
    movers = (moving,) if second is None else (moving, second)
    constraints = []
    for line in lines:
        old = sum(side(line, point) for point in points)
        if abs(old) >= minimum + count + len(movers):
            continue
        constraints.append((old, event(axis, line), tuple(event(m, line) for m in movers)))
    partitions = []
    for i in range(len(movers)):
        cuts = sorted({v[i][0] for _, _, v in constraints if v[i][0] is not None})
        width = 2 * len(cuts) + 1
        partitions.append(({at: 2 * j + 1 for j, at in enumerate(cuts)}, (1 << width) - 1))
    first_width = partitions[0][1].bit_length()
    allowed = partitions[0][1]
    if second is not None:
        total_width = first_width * partitions[1][1].bit_length()
        allowed = (1 << total_width) - 1
        repeat = allowed // partitions[0][1]
    levels = defaultdict(list)
    for old, (cut, step), events in constraints:
        regions = sides_by_cell(*events[0], *partitions[0])
        if second is not None:
            other = sides_by_cell(*events[1], *partitions[1])
            regions = product_regions(regions, first_width, other, repeat)
        if cut is None:
            allowed &= sum(m for v, m in regions.items() if abs(old + count * step + v) >= minimum)
        else:
            levels[cut].append((old, step, regions))
    after = [allowed] + [0] * count
    for cut in sorted(levels):
        next_after = [0] * (count + 1)
        before = 0
        for placed in range(count + 1):
            # Any further points may be placed in the open interval before this cut.
            before |= after[placed]
            if not before:
                continue
            for at in range(1 + int(placed < count)):
                cells = before
                for old, step, regions in levels[cut]:
                    fixed = old + step * (count - 2 * placed - at)
                    cells &= sum(m for v, m in regions.items() if abs(fixed + v) >= minimum)
                next_after[placed + at] |= cells
        after = next_after
        if not any(after):
            return False
    return any(after)
