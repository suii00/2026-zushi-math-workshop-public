"""Construct the best asymptotic unit packing with positive literals only."""

from collections import Counter
from math import gcd

from audit_repeated_packing225 import MODULUS, PERIOD, physical_packing, shortest_residue_path


TEMPLATES = (
    (1, (4, 4, 4, 2)),
    (11, (8, 4, 2)),
    (2, (8, 2, 1, 1, 1, 1)),
    (1, (8, 1, 1, 1, 1, 1, 1)),
)
PROPER = {
    0: (1, 15, 1, ((1, (1, 2, 4, 8)),)),
    3: (4, 12, 12, ((12, (1, 2)), (2, (8,) * 6), (1, (4,) * 12))),
    5: (8, 10, 2, ((2, (1, 4)), (1, (2, 2, 8, 8)))),
}


def supports(residues, coefficient):
    if len(residues) % 2:
        slopes = (1, 1, -2) + (1, -1) * ((len(residues) - 3) // 2)
    else:
        slopes = (1, -1) * (len(residues) // 2)
    assert len(residues) == len(slopes) and sum(slopes) == 0
    total = sum(residues)
    assert (coefficient - total) % 15 == 0
    start = (coefficient - total) // 15
    for k in range(15):
        support = []
        for i, (residue, slope) in enumerate(zip(residues, slopes)):
            phase = ((start if not i else 0) + slope * k) % 15
            value = residue + 15 * phase
            support.append(value if value <= MODULUS // 2 else value - MODULUS)
        yield tuple(support)


def pack(templates, repeats, coefficient):
    total = Counter()
    for count, residues in templates:
        for residue in residues:
            total[residue] += count
    assert total == dict.fromkeys((1, 2, 4, 8), repeats)
    family = tuple((count, support) for count, residues in templates
                   for support in supports(residues, coefficient))
    packing = physical_packing(repeats, family, coefficient)
    assert all(sign == 1 for support in packing for _, sign in support)
    return len(packing)


def main():
    powers = {pow(2, i, MODULUS) for i in range(PERIOD)}
    assert powers == {r + 15*j for r in (1, 2, 4, 8) for j in range(15)}

    for goal in (1, MODULUS-1):
        edges = tuple((p, 16 if p == 1 and goal == 1 else p % 15) for p in powers)
        cost = shortest_residue_path(edges, goal)
        total_weight = sum(weight for _, weight in edges)
        assert (cost, total_weight) == ((16, 240) if goal == 1 else (14, 225))
        print("coefficient residue, minimum cost, cost per period", goal, cost, total_weight)

    size = pack(TEMPLATES, 14, MODULUS-1)
    assert size == 225
    print("verified positive-only block columns, independent inputs", 14 * PERIOD, size)
    print("optimal asymptotic columns per independent input 56/15")

    print("proper target modulus, normalized coefficient, minimum cost, columns, independent inputs")
    for target in (3, 5, 9, 15, 25, 45, 75):
        step = MODULUS // target
        normalized = {15: 0, 3: 3, 5: 5}[gcd(step, 15)]
        multiplier, bound, repeats, templates = PROPER[normalized]
        for residue in range(1, MODULUS):
            if gcd(residue, MODULUS) == step:
                assert any(residue * s % 15 == normalized for s in (1, 2, 4, 8))
        coefficient = min(step * p % MODULUS for p in powers if step * p % 15 == normalized)
        edges = tuple((p, multiplier * p % 15) for p in powers)
        assert shortest_residue_path(edges, coefficient) == bound
        assert sum(weight for _, weight in edges) == 225
        size = pack(templates, repeats, coefficient)
        assert bound * size == 225 * repeats
        print(target, coefficient, bound, PERIOD * repeats, size)


if __name__ == "__main__":
    main()
