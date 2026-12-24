"""Audit the exact XOR slice and look for its extension to the next slice."""
import argparse
from collections import Counter
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'research-round-3/gale'))
from check_box17 import losing_table


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('limit', type=int, default=48, nargs='?')
    args = parser.parse_args()
    limit = args.limit
    records = losing_table(limit)
    classified = Counter()
    shifted_mismatches = Counter()
    first_difference = {}
    p2 = []
    special_rows = Counter()
    for (a, b, c, d), cold in records.items():
        if a > 3 or b == 0:
            continue
        classified[a, cold] += 1
        if a == 0:
            assert cold == (((b - 1) ^ (c - 1) ^ (d - 1)) == 0)
        if a == 1:
            assert cold == ((b ^ c ^ d) == 0)
        if a == b == 2:
            assert cold == (c == d)
            special_rows['22', cold] += 1
        if (a, b) == (2, 3):
            expected = c >= 5 and (c - 1) // 4 == (d - 1) // 4 and ((c - 1) ^ (d - 1)) == 3
            assert cold == expected, (a, b, c, d)
            special_rows['23', cold] += 1
        if a in (2, 3):
            for offset in range(-2, a + 1):
                predicts = ((b - offset) ^ (c - offset) ^ (d - offset)) == 0
                if predicts != cold:
                    shifted_mismatches[a, offset] += 1
                    first_difference.setdefault((a, offset), ((a, b, c, d), cold))
            if cold and a == 2:
                p2.append((b, c, d))
    print(f'legal moves checked independently on {len(records)} ordered four piles')
    for a in range(4):
        print(f'minimum {a}: positions={classified[a, False] + classified[a, True]} P={classified[a, True]}')
    for row in ('22', '23'):
        print(f'fixed row {row}: positions={special_rows[row, False] + special_rows[row, True]} P={special_rows[row, True]}')
    for key, count in sorted(shifted_mismatches.items()):
        print(f'minimum {key[0]}, subtract {key[1]} from other heaps: {count} mismatches; first {first_difference[key]}')
    print('initial witnesses for minimum 2:')
    for b in range(2, 8):
        print(b, [(c, d) for bb, c, d in p2 if bb == b][:12])


if __name__ == '__main__':
    main()
