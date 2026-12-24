"""Check every new certificate record using the sorted recurrence at each length."""
from collections import defaultdict
import gzip
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'research-round-2/games-sequences'))
from pass_states import independent_masks


def original_order(mask, width):
    """Translate the sorted solver's stored suffix bits to the certificate order."""
    converted = 0
    while mask:
        lowest = mask & -mask
        lane, z = divmod(lowest.bit_length() - 1, width)
        converted |= 1 << ((width * width - 1 - lane) * width + z)
        mask ^= lowest
    return converted


def solve(length, cap):
    width = 1 << length
    return {head: original_order(bits, width)
            for head, bits in independent_masks(cap * width, width).items()}


def main():
    short = defaultdict(int)
    for length, offset in enumerate((0, 1, 9)):
        for head, mask in solve(length, 256).items():
            short[head] |= mask << offset
    long = solve(3, 128)
    assert (0, 0, 127) not in short and (0, 0, 127) not in long
    short[(0, 0, 127)] = 0

    by_short = defaultdict(set)
    for head in short.keys() | long.keys():
        if max(head) < 128:
            by_short[short[head]].add(long.get(head, 0))
    split = {key for key, refinements in by_short.items() if len(refinements) > 1}
    keys = sorted((key, suffix) for key in set(short.values())
                  for suffix in (by_short[key] if key in split else {0}))
    assert len(keys) == 137116 and len(split) == 4361

    wide = solve(4, 128)
    seen = defaultdict(set)
    with gzip.open(Path(__file__).with_name('cube-witnesses.tsv.gz'), 'rt') as source:
        for line in source:
            owner, code, expected = line.split()
            word = int(code)
            head = word >> 16, (word >> 8) & 255, word & 255
            assert max(head) < 128
            s = short.get(head, 0)
            key = s, (long.get(head, 0) if s in split else 0)
            assert keys[int(owner)] == key
            mask = wide.get(head, 0)
            assert mask == int(expected, 16) and mask not in seen[key]
            seen[key].add(mask)
    assert all(len(values) >= 2 for values in seen.values())
    states = len(keys) + sum(len(values) - 1 for values in seen.values())
    print(f'old keys={len(keys)}, split choice={len(split)}')
    print(f'checked group memberships={len(seen)}, unique replies={sum(map(len, seen.values()))}')
    print(f'lower bound={states}')


if __name__ == '__main__':
    main()
