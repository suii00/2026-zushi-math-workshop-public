"""Check Gale Nim matching invariants with exact periodic and direct game solvers."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from sys import path

path.insert(0, str(Path(__file__).resolve().parents[2] / 'research-round-16' / 'gale'))
from fixed_heads import fixed_row


@lru_cache(maxsize=None)
def losing(position):
    if sum(h > 0 for h in position) <= 1:
        return True
    for i, h in enumerate(position):
        for smaller in range(h):
            child = tuple(sorted((*position[:i], smaller, *position[i+1:])))
            if losing(child):
                return False
    return True


def check_rows():
    pairs = list(combinations(range(2, 18), 2))
    for a, b in pairs:
        row = fixed_row(a, b)
        period = len(row.cycle)
        assert period % 2 == 0
        assert Counter(row.cycle) == Counter(-gap for gap in row.cycle)
        cut_start = max(2, len(row.prefix)) + a + b
        cuts = []
        for c in range(cut_start, cut_start + period):
            d = row.value(c)
            assert row.value(d) == c and (d - c) % period != 0
            crossings = sum(row.value(i) >= c for i in range(c - a - b, c))
            assert crossings % 2 == (c - ((a ^ b) == 1)) % 2
            cuts.append(crossings)
        assert 2 * sum(cuts) == sum(map(abs, row.cycle))
        assert row.value(0) != 0 and (row.value(1) == 1) == ((a ^ b) == 1)
    print(f'{len(pairs)} distinct head pairs, 2 <= a < b <= 17: matching, cut parity and mean verified')


def check_direct():
    total = 0
    for a, b in combinations_with_replacement(range(1, 9), 2):
        row = fixed_row(a, b)
        for c, d in combinations_with_replacement(range(13), 2):
            direct = losing(tuple(sorted((a, b, c, d))))
            assert direct == (row.value(c) == d)
            if a >= 2 and c == d == 1:
                assert direct == ((a ^ b) == 1)
            if a >= 2 and c == d and c >= 2:
                assert direct == (a == b)
            total += 1
    print(f'{total} direct game comparisons, {losing.cache_info().currsize} positions')


if __name__ == '__main__':
    check_rows()
    check_direct()
