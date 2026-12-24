"""Recompute both lower bounds and the content of both witness files."""

from array import array
from collections import defaultdict
import gzip
from itertools import product
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[2]


def profiles(table, digits, first, third):
    step = 2**digits
    result = defaultdict(int)
    for a in range(first * step):
        a_head, a_tail = divmod(a, step)
        for b in range(first * step):
            c = table[a * 1024 + b]
            if c >= third * step:
                continue
            b_head, b_tail = divmod(b, step)
            c_head, c_tail = divmod(c, step)
            # Convert the independently found completion to the witness file's
            # bit order. The pair of first-two suffixes indexes lanes in reverse.
            slot = (step**2 - 1 - a_tail * step - b_tail) * step + c_tail
            result[a_head, b_head, c_head] |= 1 << slot
    return result


def decode(code):
    return code >> 16, (code >> 8) & 255, code & 255


def main(table_file):
    table = array('H', table_file.read_bytes())
    if sys.byteorder == 'big':
        table.byteswap()
    assert len(table) == 1024**2 and max(table) < 2048
    print(f'legal-move DP: {len(table)} completions in first-two rows, max third={max(table)}')
    original = profiles(table, 2, 128, 256)
    original_masks = [mask for (a, b, _), mask in original.items() if a <= b]
    assert (len(original_masks), len(set(original_masks))) == (34038, 14172)
    print(f'published two-column calculation: {len(original_masks)} prefixes, '
          f'{len(set(original_masks))} distinct nonempty profiles')
    short = defaultdict(int)
    for digits, offset in ((0, 0), (1, 1), (2, 9)):
        for prefix, mask in profiles(table, digits, 256, 256).items():
            short[prefix] |= mask << offset
    long = profiles(table, 3, 128, 128)
    assert (0, 0, 127) not in short and (0, 0, 127) not in long

    base = set(short.values()) | {0}
    subdivide = defaultdict(set)
    # Unlisted prefixes have exactly key (0,0), attained by (0,0,127).
    subdivide[0].add(0)
    for prefix in short.keys() | long.keys():
        if max(prefix) < 128:
            subdivide[short.get(prefix, 0)].add(long.get(prefix, 0))
    split = {value for value, signatures in subdivide.items() if len(signatures) > 1}
    old_keys = [(s, t) for s in split for t in subdivide[s]] + [(s, 0) for s in base - split]
    old_ids = {key: i for i, key in enumerate(sorted(old_keys))}
    assert (len(base), len(split), len(old_ids)) == (107644, 4361, 137116)
    print(f'old keys: short={len(base)}, split={len(split)}, final={len(old_ids)}')

    def owner(prefix):
        s = short.get(prefix, 0)
        return old_ids[s, long.get(prefix, 0) if s in split else 0]

    wide = profiles(table, 4, 64, 128)

    def audit(cap, witness_lines, has_mask):
        groups = defaultdict(set)
        for prefix in product(range(64), range(64), range(cap)):
            groups[owner(prefix)].add(wide.get(prefix, 0))
        selected = {(key, mask) for key, masks in groups.items()
                    if len(masks) > 1 for mask in masks}
        checked = set()
        for line in witness_lines:
            key, code, *stored_mask = line.split()
            prefix = decode(int(code))
            assert prefix[0] < 64 and prefix[1] < 64 and prefix[2] < cap
            assert owner(prefix) == int(key)
            mask = wide.get(prefix, 0)
            if has_mask:
                assert int(stored_mask[0], 16) == mask
            record = int(key), mask
            assert record not in checked
            checked.add(record)
        assert checked == selected
        split_groups = sum(len(masks) > 1 for masks in groups.values())
        bound = len(old_ids) + len(selected) - split_groups
        print(f'third prefix < {cap}, strict groups={split_groups}, witness profiles={len(checked)}, bound={bound}')
        return selected

    with gzip.open(ROOT / 'research-round-7/pass/groups.tsv.gz', 'rt') as chunk:
        cube = audit(64, chunk, True)
    with (ROOT / 'research-round-9/pass/rect-codes.tsv').open() as chunk:
        rectangle = audit(128, chunk, False)
    print(f'cube witness profiles retained in the rectangle: {len(cube & rectangle)} / {len(cube)}')


if __name__ == '__main__':
    main(Path(sys.argv[1]))
