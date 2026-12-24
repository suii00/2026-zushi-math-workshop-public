"""Independently test the row-one single-query criterion on short words."""

from itertools import combinations, product

from audit_bounded_projections import candidate, legal_replay, observe


def check_separating_cases(n):
    # The two special literals yield an affine parity of at most two inputs.
    full = (1 << (1 << n)) - 1
    variables = [sum(1 << x for x in range(1 << n) if x & (1 << i)) for i in range(n)]
    parity = {0, *variables, *(a ^ b for a, b in combinations(variables, 2))}
    parity.update([full ^ value for value in parity])
    # All nonempty faces, and the empty face. Each is a possible exceptional set.
    faces = {full}
    for v in variables:
        faces |= {f & high for f in faces for high in (v, full ^ v)}
    faces.add(0)
    assert len(faces) == 3**n + 1
    for modulus in range(2, n):
        target = sum(1 << x for x in range(1 << n) if x.bit_count() % modulus == 0)
        possible = any(target ^ p in faces for p in parity)
        assert possible == (n == 3 and modulus == 2)
    return len(faces), len(parity)


def small_constructions(n, row):
    for m in range(2, 11):
        if n > m and (n, m) != (3, 2):
            continue
        for bits in product((0, 1), repeat=n):
            value = sum(x << i for i, x in enumerate(bits))
            if n < m:
                b, c = (1 << (n + 1)) + value, 1 << (n + 1)
            elif n == m:
                base = 1 << (n + 1)
                b, c = base + (value >> 1), base + (value & ((1 << (n - 1))-1))
            else:
                x, y, z = bits
                b, c = 2*x + z, 2*(1-y) + z
            assert (row.value(b) == c) == (sum(bits) % m == 0)


if __name__ == '__main__':
    rows = [candidate(values) for values in observe(1, 128)]
    legal_replay(rows)
    for n in range(1, 10):
        small_constructions(n, rows[1])
        faces, parities = check_separating_cases(n)
        print(f'{n} inputs: {faces} faces, {parities} affine parities, all target moduli agree')
