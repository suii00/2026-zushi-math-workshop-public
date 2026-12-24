"""Exact upper and lower certificates for repeated 60-bit signed-support packing."""

from collections import defaultdict
from heapq import heappop, heappush
from math import gcd


MODULUS = 225
PERIOD = 60
REPEATS = 30
QUARTER = frozenset((2, 4, 11, 19, 26, 32, 34, 41, 49, 56, 62, 64, 71, 73, 79, 86, 88, 94, 101, 109))
THREE_QUARTERS = frozenset((31, 61, 74, 89))

# Number of independent inputs of each signed unit-magnitude support type.
FAMILY = (
    (30, (1,)),
    (30, (-7, 8)),
    (30, (-13, 14)),
    (30, (-16, 17)),
    (29, (-22, 23)),
    (30, (-28, 29)),
    (30, (-31, 32)),
    (25, (-37, 38)),
    (30, (-43, 44)),
    (30, (-46, 47)),
    (1, (-52, 53)),
    (30, (-58, 59)),
    (30, (-61, 62)),
    (16, (-67, 68)),
    (30, (-73, 74)),
    (30, (-76, 77)),
    (30, (-82, 83)),
    (30, (-88, 89)),
    (30, (-91, 92)),
    (1, (-97, 98)),
    (30, (-103, 104)),
    (30, (-106, 107)),
    (14, (-112, -112)),
    (5, (-2, -34, 37)),
    (15, (-2, -53, 56)),
    (9, (-2, -98, 101)),
    (5, (4, 38, -41)),
    (14, (-11, -52, 64)),
    (14, (19, 53, -71)),
    (15, (19, 98, 109)),
    (1, (-22, -101, -101)),
    (1, (23, 94, 109)),
    (15, (-26, -52, 79)),
    (14, (-26, -67, 94)),
    (5, (34, 64, -97)),
    (14, (34, 68, -101)),
    (24, (-41, -86, -97)),
    (1, (49, 64, -112)),
    (1, (-56, -56, -112)),
    (5, (64, 64, 98)),
    (1, (-2, -4, -109, -109)),
    (6, (4, 4, 4, -11)),
    (3, (4, 4, 109, 109)),
    (1, (-11, -11, -11, 34)),
    (5, (-11, -71, -71, -71)),
    (2, (-11, 79, 79, 79)),
    (1, (19, -41, -101, -101)),
    (1, (-26, 49, 49, -71)),
    (1, (34, 34, 34, -101)),
    (2, (34, -86, -86, -86)),
    (9, (49, 49, 49, 79)),
    (2, (-56, -56, -56, -56)),
    (5, (-56, 94, 94, 94)),
    (2, (-101, 109, 109, 109)),
)


def dual_weights(magnitudes):
    assert QUARTER <= magnitudes and THREE_QUARTERS <= magnitudes
    assert not (QUARTER & THREE_QUARTERS) and 1 not in QUARTER | THREE_QUARTERS
    weights = dict.fromkeys(magnitudes, 2)
    weights.update(dict.fromkeys(QUARTER, 1))
    weights.update(dict.fromkeys(THREE_QUARTERS, 3))
    weights[1] = 4
    return weights


def shortest_residue_path(edges, goal):
    distances = {0: 0}
    queue = [(0, 0)]
    while queue:
        distance, residue = heappop(queue)
        if residue == goal:
            return distance
        if distance != distances[residue]:
            continue
        for change, cost in edges:
            target = (residue + change) % MODULUS
            candidate = distance + cost
            if target not in distances or candidate < distances[target]:
                distances[target] = candidate
                heappush(queue, (candidate, target))
    raise AssertionError("target residue must be reachable")


def physical_packing(repeats, family, coefficient):
    slots = defaultdict(list)
    for exponent in range(PERIOD * repeats):
        residue = pow(2, exponent, MODULUS)
        magnitude = min(residue, MODULUS - residue)
        slots[magnitude].append(exponent)
    assert len(slots) == PERIOD and all(len(row) == repeats for row in slots.values())
    packing = []
    for count, terms in family:
        assert sum(terms) % MODULUS == coefficient
        for _ in range(count):
            support = []
            for term in terms:
                exponent = slots[abs(term)].pop()
                sign = 1 if pow(2, exponent, MODULUS) == term % MODULUS else -1
                assert sign * pow(2, exponent, MODULUS) % MODULUS == term % MODULUS
                support.append((exponent, sign))
            assert sum(sign * pow(2, exponent, MODULUS) for exponent, sign in support) % MODULUS == coefficient
            packing.append(tuple(support))
    assert all(not row for row in slots.values())
    return tuple(packing)


def main():
    units = {i for i in range(1, MODULUS) if gcd(i, MODULUS) == 1}
    powers = {pow(2, j, MODULUS) for j in range(PERIOD)}
    assert pow(2, PERIOD, MODULUS) == 1 and len(powers) == PERIOD
    assert powers | {MODULUS - p for p in powers} == units
    weights = dual_weights({min(r, MODULUS-r) for r in units})
    edges = tuple((s * magnitude, weight) for magnitude, weight in weights.items() for s in (-1, 1))
    cost = shortest_residue_path(edges, 1)
    assert cost == 4 and sum(weights.values()) == 106
    assert all(sum(weights[abs(term)] for term in terms) == 4 for _, terms in FAMILY)
    packing = physical_packing(REPEATS, FAMILY, 1)
    assert len(packing) * cost == REPEATS * sum(weights.values())
    print("distinct unit magnitudes and minimum weighted cost", len(weights), cost)
    print("total weighted cost per sixty columns", sum(weights.values()))
    print("verified block columns, independent inputs", PERIOD * REPEATS, len(packing))
    print("optimal asymptotic columns per independent input 120/53")


if __name__ == "__main__":
    main()
