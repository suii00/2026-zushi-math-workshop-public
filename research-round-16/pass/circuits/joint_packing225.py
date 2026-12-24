"""Verify the sharp packing number of one 60-bit literal block modulo 225."""

from functools import cache
from itertools import combinations, product
from math import gcd
from random import Random


MODULUS = 225
WIDTH = 60
RESIDUES = tuple(pow(2, i, MODULUS) for i in range(WIDTH))
FULL_MASK = (1 << WIDTH) - 1

# Signed, one-based bit positions. A negative index uses a complemented literal.
LANES = (
    (1,), (4, 56), (-5, 34), (6, -9), (8, 52), (10, -17), (12, 48),
    (-13, 38), (14, -25), (16, 44), (18, -33), (20, 40), (-21, 42),
    (22, -41), (24, 36), (26, -49), (28, 32), (-29, 46), (30, -57),
    (-37, 50), (-45, 54), (-53, 58), (3, 55, 60), (7, 11, 15, 23),
    (19, 27, 31, 39), (35, 43, 47, 51),
)


def literal_masks(group):
    positive = sum(1 << (index - 1) for index in group if index > 0)
    negative = sum(1 << (-index - 1) for index in group if index < 0)
    return positive, negative


def check_construction():
    masks = [literal_masks(lane) for lane in LANES]
    used = 0
    for positive, negative in masks:
        assert not (positive & negative or (positive | negative) & used)
        assert (positive - negative) % MODULUS == 1
        used |= positive | negative
    assert used == FULL_MASK ^ (1 << 1) ^ (1 << 58)
    assert sum(negative for _, negative in masks) % MODULUS == 14
    assert pow(2, WIDTH, MODULUS) == 1
    rng = Random(225)
    words = [[], [False], [True], *([j == i for j in range(26)] for i in range(26))]
    for n in (25, 26, 27, 224, 225, 226, 450, 711):
        words.extend([[True] * n, [False] * n, [bool(rng.getrandbits(1)) for _ in range(n)]])
    for word in words:
        blocks = (len(word) + 25) // 26
        y = 675 + (6 - 14 * blocks) % MODULUS
        for start in range(0, len(word), 26):
            bits = word[start:start + 26]
            digit = sum(p if i < len(bits) and bits[i] else n for i, (p, n) in enumerate(masks))
            assert digit < 1 << WIDTH
            y = (y << WIDTH) | digit
        assert y >= 456 and y % MODULUS == (6 + sum(word)) % MODULUS
    print(f'witness: {len(LANES)} lanes, {used.bit_count()} positions, '
          f'offset 14, {len(words)} multi-length checks')


def signed_supports(places, size):
    """Return each support once, regardless of how many signs yield one."""
    signs = tuple(product((-1, 1), repeat=size))
    for indices in combinations(places, size):
        values = [RESIDUES[i] for i in indices]
        if any(sum(a * b for a, b in zip(sign, values)) % MODULUS == 1 for sign in signs):
            yield sum(1 << i for i in indices)


def can_fill(mask, count, options):
    """Place count disjoint signed supports of size at least three."""
    by_bit = {1 << i: [] for i in range(WIDTH) if mask & (1 << i)}
    for support in options:
        if support & mask == support:
            for bit, items in by_bit.items():
                if support & bit:
                    items.append(support)

    @cache
    def search(remaining, needed):
        if not needed:
            return True
        slack = remaining.bit_count() - 3 * needed
        if slack < 0:
            return False
        candidates = (
            (bit, [item for item in items if item & remaining == item and item.bit_count() <= 3 + slack])
            for bit, items in by_bit.items() if bit & remaining
        )
        bit, containing = min(candidates, key=lambda entry: len(entry[1]))
        if any(search(remaining ^ item, needed - 1) for item in containing):
            return True
        return slack > 0 and search(remaining ^ bit, needed)

    return search(mask, count)


def check_upper_bound():
    signed_units = {sign * value % MODULUS for value in RESIDUES for sign in (-1, 1)}
    assert signed_units == {k for k in range(MODULUS) if gcd(k, MODULUS) == 1}
    places = range(WIDTH)
    assert list(signed_supports(places, 1)) == [1]
    pairs = list(signed_supports(places, 2))
    assert len(pairs) == 22 and len({i for p in pairs for i in places if p & (1 << i)}) == 44
    assert [p for p in pairs if p & 1] == [3]
    short = [mask for size in (3, 4) for mask in signed_supports(places, size)]
    cases = 0
    for singleton in (1, 0):
        available_pairs = [p for p in pairs if not p & singleton]
        for omitted in range(3 if singleton else 2):
            local_cases = 0
            for unused in combinations(available_pairs, omitted):
                taken = [p for p in available_pairs if p not in unused]
                mask = FULL_MASK ^ (singleton | sum(taken))
                needed = 27 - len(taken) - singleton
                slack = mask.bit_count() - 3 * needed
                assert 0 <= slack <= 2
                options = [p for p in short if p & mask == p]
                if slack == 2:
                    positions = [i for i in places if mask & (1 << i)]
                    options.extend(signed_supports(positions, 5))
                assert not can_fill(mask, needed, options), (singleton, omitted, mask)
                local_cases += 1
            cases += local_cases
            print(f'singleton={singleton}, omitted pairs={omitted}, ruled out={local_cases}')
    assert cases == 255
    print(f'27 impossible in all {cases} cases; optimum {len(LANES)}')


if __name__ == '__main__':
    check_construction()
    check_upper_bound()
