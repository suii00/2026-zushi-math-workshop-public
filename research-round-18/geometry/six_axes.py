"""Index six thin lines using connected components of their positive-site graph."""
from collections import defaultdict
from functools import cache
from pathlib import Path
from struct import iter_unpack
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'research-round-16/geometry'))
import fifteen_three_triples15 as trial
from fifteen_thin_incidence15 import THIN_AXES, expand, graph, positive_sites


@cache
def component_buckets():
    neighbors, sites = graph(positive_sites(THIN_AXES), len(THIN_AXES))
    current = {1 << i for i in range(len(THIN_AXES))}
    buckets = defaultdict(list)
    for size in range(1, 7):
        for group in current:
            bonus = sum(max(0, (group & site).bit_count()+rich-2) for site, rich in sites)
            adjacent, rest = group, group
            while rest:
                bit = rest & -rest
                adjacent |= neighbors[bit.bit_length()-1]
                rest ^= bit
            buckets[size, bonus].append((group, adjacent))
        if size < 6:
            current = expand(current, neighbors)
    return buckets


def partitions(total, maximum):
    if total == 0:
        yield ()
    for size in range(min(total, maximum), 0, -1):
        for tail in partitions(total-size, size):
            yield (size,) + tail


@cache
def indexed(minimum):
    buckets = component_buckets()
    maximum = (0,1,1,3,5,7,9)
    masks = []
    def choose(parts, needed, group=0, forbidden=0, last=0, previous=0):
        if not parts:
            if needed <= 0:
                masks.append(group)
            return
        size, tail = parts[0], parts[1:]
        lower = max(0, needed - sum(maximum[k] for k in tail))
        for bonus in range(lower, maximum[size]+1):
            for component, adjacent in buckets[size, bonus]:
                if component & forbidden or (size == previous and component <= last):
                    continue
                choose(tail, needed-bonus, group | component, forbidden | adjacent, component, size)
    for parts in partitions(6,6):
        choose(parts, minimum)
    assert len(set(masks)) == len(masks)
    width = 8*((len(masks)+63)//64)
    rows = [bytearray(width) for _ in THIN_AXES]
    for i, mask in enumerate(masks):
        while mask:
            bit = mask & -mask
            rows[bit.bit_length()-1][i//8] |= 1 << (i % 8)
            mask ^= bit
    print('six-axis catalogue for bonus >=', minimum, 'has', len(masks), 'sets', flush=True)
    return masks, width, [int.from_bytes(row,'little') for row in rows]


def groups(eligible, count, minimum):
    assert count == 6
    masks, width, rows = indexed(minimum)
    options = {trial.THIN_INDEX[line]:(line, roles) for line, roles in eligible}
    survivors = (1 << len(masks)) - 1
    for axis, row in enumerate(rows):
        if axis not in options:
            survivors &= ~row
    for k, (word,) in enumerate(iter_unpack('<Q',survivors.to_bytes(width,'little'))):
        while word:
            bit = word & -word
            mask = masks[64*k+bit.bit_length()-1]
            axes = []
            while mask:
                axis = mask & -mask
                axes.append(options[axis.bit_length()-1])
                mask ^= axis
            yield tuple(axes)
            word ^= bit


if __name__ == '__main__':
    trial.thin_groups = groups
    trial.main()
