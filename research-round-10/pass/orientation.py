"""Refine the certified old keys with four bits in every input orientation."""
import argparse
from collections import defaultdict
from itertools import product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
for directory in ('research-round-4/pass', 'research-round-2/games-sequences'):
    sys.path.insert(0, str(ROOT / directory))
from make_certificate import pass_table
from large_witnesses import representatives
from pass_states import independent_masks


def encode(a, b, c):
    return (a << 16) | (b << 8) | c


def profiles(table, digits, cap):
    width = 1 << digits
    masks = defaultdict(int)
    for a, row in enumerate(table[:width * cap]):
        x, i = divmod(a, width)
        for b, c in enumerate(row[:width * cap]):
            if c < width * cap:
                y, j = divmod(b, width)
                z, k = divmod(c, width)
                bit = (width**2 - 1 - i * width - j) * width + k
                masks[encode(x, y, z)] |= 1 << bit
    return dict(masks)


def reorder_independent(side):
    masks = {}
    for head, source in independent_masks(side, 16).items():
        mask = 0
        while source:
            bit = source & -source
            lane, last = divmod(bit.bit_length() - 1, 16)
            mask |= 1 << ((255 - lane) * 16 + last)
            source ^= bit
        masks[encode(*head)] = mask
    return masks


def counted(heads, old_index, split, short, long, wide, output=None):
    groups = defaultdict(dict)
    for a, b, c in heads:
        code = encode(a, b, c)
        s = short.get(code, 0)
        t = long.get(code, 0) if s in split else 0
        groups[old_index[s, t]].setdefault(wide.get(code, 0), code)
    strict = {key: masks for key, masks in groups.items() if len(masks) > 1}
    reps = sum(map(len, strict.values()))
    if output:
        import gzip
        with output.open('wb') as raw, gzip.GzipFile(fileobj=raw, mode='wb', filename='', mtime=0) as dst:
            for key, masks in sorted(strict.items()):
                for mask, code in sorted(masks.items()):
                    dst.write(f'{key}\t{code}\t{mask:x}\n'.encode())
    return len(strict), reps, len(old_index) + reps - len(strict)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--witnesses', type=Path)
    args = parser.parse_args()
    table = pass_table(2048)
    old, split = representatives(table)
    split = set(split)
    old_index = {(s, t): index for index, (s, t, _) in enumerate(old)}
    short = defaultdict(int)
    for digit, bias in enumerate((0, 1, 9)):
        for code, mask in profiles(table, digit, 256).items():
            short[code] |= mask << bias
    long = profiles(table, 3, 128)
    wide = profiles(table, 4, 128)
    independent = reorder_independent(2048)
    assert wide == independent
    print(f'exact ordered nonzero profiles: {len(wide)}; match sorted triple recurrence', flush=True)
    def run(label, heads, output=None):
        g, r, lower = counted(heads, old_index, split, short, long, wide, output)
        print(f'{label}: old groups={g}; replacements={r}; lower bound={lower}', flush=True)
    run('third coordinate extended', product(range(64), range(64), range(128)))
    run('all three orientations, at most one high head',
        (p for p in product(range(128), repeat=3) if sum(x >= 64 for x in p) <= 1))
    run('symmetric cube <96', product(range(96), repeat=3))
    run('symmetric cube <128', product(range(128), repeat=3), args.witnesses)


if __name__ == '__main__':
    main()
