"""Certify that equality in the signed 53T/2 bound requires thirty periods."""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import gcd
from pathlib import Path

from audit_repeated_packing225 import dual_weights
from joint_packing225 import LANES


# Entries are indexed by the ascending representatives of units modulo sign.
FACE_WEIGHT = (
    0,0,0,0,0,0,-1,1,1,-1,0,0,0,0,-1,1,-1,1,0,0,
    0,0,-1,1,1,-1,0,0,0,0,-1,1,-1,1,0,0,0,0,1,-1,
    1,-1,0,0,0,0,1,-1,1,-1,0,0,0,0,-1,1,1,-1,0,0,
)
COLOUR_THREE = (
    0,1,1,1,2,0,0,0,0,0,2,0,0,2,0,0,0,0,0,2,
    1,1,0,0,0,0,1,1,2,0,0,0,0,0,2,0,0,2,0,0,
    0,0,0,2,1,1,0,0,0,0,1,1,2,0,0,0,0,0,2,0,
)
COLOUR_FIVE = (
    0,1,1,3,2,2,0,0,0,0,0,4,1,3,0,0,0,0,4,0,
    0,4,0,0,0,0,3,1,4,0,0,0,0,0,2,2,3,1,0,0,
    0,0,1,3,2,2,0,0,0,0,0,4,1,3,0,0,0,0,4,0,
)


def all_tight_types(magnitudes):
    costs = dual_weights(set(magnitudes))
    for size in range(1, 5):
        signs = tuple(product((1, -1), repeat=size))
        for group in combinations_with_replacement(range(len(magnitudes)), size):
            if sum(costs[magnitudes[j]] for j in group) != 4:
                continue
            if any(sum(s*magnitudes[j] for s, j in zip(pattern, group)) % 225 == 1 for pattern in signs):
                yield group


def check_odd_witnesses(magnitudes):
    families = {periods: [] for periods in range(3, 30, 2)}
    path = Path(__file__).with_name('odd-packing225.txt')
    for line in path.read_text().splitlines():
        if not line or line.startswith('#'):
            continue
        periods, copies, *group = map(int, line.split())
        assert copies > 0 and group and all(m in magnitudes for m in group)
        signs = next(signs for signs in product((1, -1), repeat=len(group))
                     if sum(s*m for s, m in zip(signs, group)) % 225 == 1)
        families[periods].extend([tuple(s*m for s, m in zip(signs, group))] * copies)

    assert len(LANES) == 26
    for number, groups in sorted(families.items()):
        # Allocate every listed magnitude to an actual binary position.
        slots = {m: [] for m in magnitudes}
        for j in range(60*number):
            a = pow(2, j, 225)
            slots[min(a, 225-a)].append((j, a))
        for group in groups:
            physical_sum = 0
            for term in group:
                j, a = slots[abs(term)].pop()
                sign = 1 if a == term % 225 else -1
                physical_sum += sign * pow(2, j, 225)
            assert physical_sum % 225 == 1
        assert len(groups) == (53*number)//2
        print(f'{number} periods: {len(groups)} disjoint physical supports')
    print('all odd remainder classes 1 through 29 attain the integer upper bound')


def main():
    magnitudes = [j for j in range(1, 113) if gcd(j, 225) == 1]
    assert len(magnitudes) == len(FACE_WEIGHT) == len(COLOUR_THREE) == len(COLOUR_FIVE) == 60
    assert sum(FACE_WEIGHT) == 0
    groups = list(all_tight_types(magnitudes))
    hist = Counter(sum(FACE_WEIGHT[j] for j in group) for group in groups)
    assert hist == {0: 407, 1: 401, 2: 44, 3: 9}
    balanced = [group for group in groups if sum(FACE_WEIGHT[j] for j in group) == 0]
    print('tight multisets by auxiliary weight:', sorted(hist.items()))
    for p, colour in ((3, COLOUR_THREE), (5, COLOUR_FIVE)):
        assert sum(colour) % p == 1
        assert all(sum(colour[j] for j in group) % p == 0 for group in balanced)
        print(f'mod {p}: period colour 1, all {len(balanced)} balanced multisets have colour 0')
    print('equality in 53*T/2 requires 2, 3, and 5 to divide T; thirty periods suffice')
    check_odd_witnesses(magnitudes)


if __name__ == '__main__':
    main()
