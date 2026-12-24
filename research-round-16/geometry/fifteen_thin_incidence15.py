"""Finite catalogue for selected original-thin triple supports."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from struct import iter_unpack

from audit_low_usefulness import LINES, RICH, bits, side
from fifteen_general15 import crossing
from fifteen_one_triple15 import THIN, thin_hub


THIN_AXES = tuple(sorted(THIN))


@cache
def rich_mask_at(point):
    return bits(i for i in RICH if not side(LINES[i], point))


@cache
def positive_sites(rays):
    incidences = defaultdict(set)
    for i, j in combinations(range(len(rays)), 2):
        if point := crossing(rays[i], rays[j]):
            incidences[point].update((i, j))
    for i, ray in enumerate(rays):
        if point := thin_hub(ray):
            incidences[point].add(i)
    sites = []
    for point, axes in incidences.items():
        rich = rich_mask_at(point).bit_count()
        if len(axes)+rich > 2:
            sites.append((tuple(sorted(axes)), rich))
    return tuple(sorted(sites))


@cache
def bonus_requirements(count, minimum):
    """Small support patterns that force a minimum total positive bonus."""
    sites = positive_sites(THIN_AXES)
    required = [{0}, *(set() for _ in range(minimum))]
    for axes, rich in sites:
        choices = []
        for size in range(1, len(axes)+1):
            value = size+rich-2
            if value > 0:
                choices.extend((bits(part), value) for part in combinations(axes, size))
        for value in range(minimum-1, -1, -1):
            for group in required[value]:
                for mask, bonus in choices:
                    expanded = group | mask
                    if expanded.bit_count() <= count:
                        required[min(minimum,value+bonus)].add(expanded)

    return frozenset(required[minimum])


@cache
def axis_sets_with_bonus(count, minimum):
    return masks_with_size(bonus_requirements(count, minimum), count)


def compatible_sparse_axis_masks(count, minimum, available):
    enough = (mask for mask in bonus_requirements(count, minimum) if mask & available == mask)
    return masks_with_size(enough, count, available)


@cache
def indexed_axis_sets(count, minimum):
    masks = tuple(sorted(axis_sets_with_bonus(count, minimum)))
    width = 8*((len(masks)+63)//64)
    positions = [bytearray(width) for _ in THIN_AXES]
    for j, mask in enumerate(masks):
        while mask:
            bit = mask & -mask
            positions[bit.bit_length()-1][j//8] |= 1 << (j % 8)
            mask ^= bit
    return masks, width, tuple(int.from_bytes(row, "little") for row in positions)


def compatible_axis_masks(count, minimum, available):
    masks, width, positions = indexed_axis_sets(count, minimum)
    survivors = (1 << len(masks))-1
    for i, excluded in enumerate(positions):
        if not available & (1 << i):
            survivors &= ~excluded
    for j, (word,) in enumerate(iter_unpack("<Q", survivors.to_bytes(width, "little"))):
        while word:
            bit = word & -word
            yield masks[64*j+bit.bit_length()-1]
            word ^= bit


def graph(sites, size):
    neighbors = [0]*size
    encoded = []
    for axes, rich in sites:
        mask = sum(1 << i for i in axes)
        encoded.append((mask, rich))
        for i in axes:
            neighbors[i] |= mask ^ (1 << i)
    return neighbors, encoded


def masks_with_size(groups, count, available=(1 << len(THIN_AXES))-1):
    result = set()
    for group in groups:
        added = count-group.bit_count()
        if not added:
            result.add(group)
            continue
        rest = tuple(i for i in range(len(THIN_AXES)) if (available ^ group) & (1 << i))
        result.update(group | bits(part) for part in combinations(rest, added))
    return frozenset(result)


@cache
def axis_sets_for_triple_sites(count):
    """Require enough three-thin intersections for nine added points."""
    needed = 3*count-18
    sites = positive_sites(THIN_AXES)
    assert all(len(axes) <= 3 for axes, _ in sites)
    triple_sites = tuple(bits(axes) for axes, _ in sites if len(axes) == 3)
    assert len(triple_sites) == 48
    selected = [{0}, *(set() for _ in range(needed))]
    for site in triple_sites:
        for used in range(needed-1,-1,-1):
            for group in selected[used]:
                mask = group | site
                if mask.bit_count() <= count:
                    selected[used+1].add(mask)
    return masks_with_size(selected[needed], count)


def expand(connected, neighbors):
    result = set()
    for group in connected:
        adjacent = 0
        vertices = group
        while vertices:
            bit = vertices & -vertices
            adjacent |= neighbors[bit.bit_length()-1]
            vertices ^= bit
        adjacent &= ~group
        while adjacent:
            bit = adjacent & -adjacent
            result.add(group | bit)
            adjacent ^= bit
    return result


def main():
    rays = tuple(sorted(THIN))
    sites = positive_sites(rays)
    print("positive sites by thin and rich incidences",
          sorted(Counter((len(axes), rich) for axes, rich in sites).items()))
    neighbors, encoded = graph(sites, len(rays))
    connected = {1 << i for i in range(len(rays))}
    component = [0]
    upper = [0]
    for e in range(1, 7):
        best = max(sum(max(0, (group & mask).bit_count()+rich-2)
                       for mask, rich in encoded) for group in connected)
        component.append(best)
        upper.append(max(upper[e-k]+component[k] for k in range(1, e+1)))
        print(e, len(connected), best, upper[e], 18-3*e+upper[e])
        if e < 6:
            connected = expand(connected, neighbors)
    assert upper == [0,1,2,3,5,7,9]
    for e, expected in ((7,3078),(8,0),(9,0)):
        candidates = axis_sets_for_triple_sites(e)
        caps = Counter(18-3*e+sum(max(0, (group & mask).bit_count()+rich-2)
                                  for mask,rich in encoded) for group in candidates)
        print("degree-three constraint", e, len(candidates), sorted(caps.items()))
        assert len(candidates) == expected
        if candidates:
            assert max(caps) == 7


if __name__ == "__main__":
    main()
