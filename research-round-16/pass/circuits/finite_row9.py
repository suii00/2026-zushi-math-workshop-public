"""Finite checks used for the length-seven single-query obstruction in row nine."""

import sys
from itertools import combinations_with_replacement, product
from audit_bounded_projections import candidate, legal_replay, observe


def five_bit_construction(row):
    def high(bits):
        z = 25
        for bit in bits:
            z = 16 * z + 5 * bit
        return z

    for bits in product((0, 1), repeat=5):
        left, right = high(bits[:4]), high(bits[1:])
        b, c = 16 * left + 3, 16 * right + 8
        assert (row.value(b) == c) == (sum(bits) % 5 == 0)
    print('five inputs: single-query equality chain verified on all 32 words')


def low_digit_budget(coefficients):
    for k in range(1, 9):
        modulus = 1 << k
        distance = sum(min(a % modulus, -a % modulus) for a in coefficients)
        if distance > 2 * (modulus - 1):
            return False
    return True


def six_variable_boundary():
    # H(0) and H(1 - e_i) are each +5 or -5. When coefficients differ,
    # let p be the smaller and let j of the six be p+10.
    possible = set()
    for initial in (-5, 5):
        for j in range(1, 6):
            p = (5 - initial - 10 * j) // 5
            coeff = (p,) * (6 - j) + (p + 10,) * j
            if low_digit_budget(coeff):
                possible.add(coeff)
    assert possible == {(-10, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 10)}
    print('six-variable endpoint slopes up to permutation:', sorted(possible))


def four_variable_fibres():
    bits = list(product((0, 1), repeat=4))
    possible = []
    for target in range(5):
        feasible = False
        for slopes in combinations_with_replacement(range(5), 4):
            hits, misses = set(), set()
            for x in bits:
                phase = sum(a * b for a, b in zip(slopes, x)) % 5
                (hits if sum(x) == target else misses).add(phase)
            if hits.isdisjoint(misses):
                feasible |= any(len(hits) <= k and len(misses) <= 5-k for k in (2, 3))
        possible.append(feasible)
    assert possible == [False, False, True, False, False]
    print('four-variable weight slices eligible for a two/three-residue fibre:', possible)


def six_candidates(row, inverted):
    shifts = sorted(set(row.offsets))
    for endpoint in shifts:
        for values in combinations_with_replacement(shifts, 6):
            if inverted:
                numerator = sum(values) - endpoint
                z = numerator // 5
                coefficients = tuple(d - z for d in values)
            else:
                numerator = sum(values) - 6 * endpoint
                z = endpoint
                coefficients = tuple(numerator // 5 + z - d for d in values)
            if numerator % 5 or not low_digit_budget(coefficients):
                continue
            allowed = (z + sum(a for i, a in enumerate(coefficients) if x & (1 << i))
                       for x in range(64) if (x.bit_count() % 5 == 0) != inverted)
            if all(value in shifts for value in allowed):
                yield z, coefficients


if __name__ == '__main__':
    rows = [candidate(values) for values in observe(9, 256)]
    legal_replay(rows)
    if len(sys.argv) == 3 and sys.argv[1] == '--six-coefficients' and sys.argv[2] in ('0', '1'):
        for intercept, coefficients in six_candidates(rows[9], bool(int(sys.argv[2]))):
            print(intercept, *coefficients)
    elif len(sys.argv) == 4 and sys.argv[1] == '--short-row' and sys.argv[3] in ('0', '1'):
        a = int(sys.argv[2])
        assert 0 <= a <= 8
        row = rows[a]
        print(row.start, row.period, *row.offsets)
        for intercept, coefficients in six_candidates(row, bool(int(sys.argv[3]))):
            print(intercept, *coefficients)
    elif len(sys.argv) == 1:
        five_bit_construction(rows[9])
        six_variable_boundary()
        four_variable_fibres()
    else:
        raise SystemExit('Usage: finite_row9.py [--six-coefficients polarity | --short-row row polarity]')
