"""Recover complement functions along bounded-difference tails of four-heap Gale Nim."""
from fractions import Fraction
from math import lcm
from pathlib import Path
from sys import path

ROOT = Path(__file__).resolve().parents[2]
path.insert(0, str(ROOT / 'research-round-16' / 'gale'))
path.insert(0, str(ROOT / 'research-round-18' / 'gale'))
from fixed_heads import fixed_row, minimal_row
from matchings import losing


def bounded_slice(rows, gap):
    density = Fraction()
    for bound, row in enumerate(rows):
        density += Fraction(row.cycle.count(gap), len(row.cycle))
        assert density <= 1
        if density == 1:
            break
    else:
        return None, density

    used = rows[:bound+1]
    start = max(len(row.prefix) for row in used)
    enough = lcm(*(len(row.cycle) for row in used if gap in row.cycle))
    colors = [None] * (start + enough)
    for b, row in enumerate(used):
        for c in range(len(colors)):
            if row.value(c) - c == gap:
                assert colors[c] is None
                colors[c] = b
    assert all(b is not None for b in colors[start:])
    answer = minimal_row(colors, start, start+enough)
    witness = next(i+len(answer.prefix) for i,b in enumerate(answer.cycle) if b == bound)
    return (bound, answer.prefix, answer.cycle, witness), density


def main():
    results = []
    for a in range(2, 8):
        rows = [fixed_row(min(a,b), max(a,b)) for b in range(32)]
        for gap in range(1, 7):
            result, density = bounded_slice(rows, gap)
            if result is None:
                print(f'a={a} gap={gap}: colors 0..31 cover density {density}')
                continue
            bound, prefix, cycle, witness = result
            results.append((a, gap, bound))
            print(f'a={a} gap={gap}: least eventual bound {bound}, '
                  f'least onset {len(prefix)}, least period {len(cycle)}, '
                  f'bound attained at c={witness} modulo {len(cycle)}')
            if a == 3 and gap in (1, 3):
                print('  prefix:', prefix, 'cycle:', cycle)
                for c in range(16):
                    direct = [b for b in range(16) if losing(tuple(sorted((a,b,c,c+gap))))]
                    recorded = prefix[c] if c<len(prefix) else cycle[(c-len(prefix)) % len(cycle)]
                    if recorded is None:
                        assert not any(b <= bound for b in direct)
                    else:
                        assert direct == [recorded]
    print(f'{len(results)} eventually periodic slices with sharp bounds')
    print('independent original-move checks for a=3, gap=1 or 3, c=0..15, b=0..15')


if __name__ == '__main__':
    main()
