"""Independent residue-walk check of the integer-attainment obstruction."""

from math import gcd

from audit_repeated_packing225 import MODULUS, dual_weights


FACE_POSITIVE = frozenset((14, 16, 29, 32, 44, 46, 59, 62, 73, 76, 88, 91, 104, 106))
FACE_NEGATIVE = frozenset((13, 17, 28, 31, 43, 47, 58, 61, 74, 77, 89, 92, 103, 107))
TAGS = {
    2: 1, 4: 1, 7: 13, 8: 2, 11: 12, 19: 5, 22: 9, 23: 6, 26: 8,
    34: 9, 37: 5, 38: 10, 41: 4, 49: 13, 52: 1, 53: 14, 64: 2, 67: 12,
    68: 3, 71: 11, 79: 6, 82: 8, 83: 7, 86: 7, 94: 10, 97: 4, 98: 11,
    101: 3, 109: 14,
}


def verify_tight_walks(weights):
    magnitudes = set(weights)
    assert FACE_POSITIVE | FACE_NEGATIVE | TAGS.keys() <= magnitudes
    assert not FACE_POSITIVE & FACE_NEGATIVE
    face = {a: int(a in FACE_POSITIVE) - int(a in FACE_NEGATIVE) for a in weights}
    tag = {a: TAGS.get(a, 0) for a in weights}
    assert sum(weights.values()) == 106 and sum(face.values()) == 0 and sum(tag.values()) % 15 == 1

    edges = [(sign * a, weight, face[a], tag[a])
             for a, weight in weights.items() for sign in (-1, 1)]
    reachable = [set() for _ in range(5)]
    reachable[0].add((0, 0, 0))
    for cost in range(4):
        for residue, face_sum, tag_sum in reachable[cost]:
            for step, weight, face_change, tag_change in edges:
                if cost + weight <= 4:
                    target = (residue + step) % 225, face_sum + face_change, (tag_sum + tag_change) % 15
                    reachable[cost + weight].add(target)

    assert all(residue != 1 for layer in reachable[:4] for residue, _, _ in layer)
    tight = [(f, t) for r, f, t in reachable[4] if r == 1]
    faces = sorted({f for f, _ in tight})
    zero_tags = sorted({t for f, t in tight if f == 0})
    assert faces == [0, 1, 2, 3] and zero_tags == [0]
    print("reachable states by exact cost", [len(layer) for layer in reachable])
    print("per-period cost, face sum, tag modulo 15", sum(weights.values()), sum(face.values()), sum(tag.values()) % 15)
    print("cost-four coefficient-one face sums", faces)
    print("zero-face coefficient-one tags modulo 15", zero_tags)


if __name__ == "__main__":
    magnitudes = {a for a in range(1, MODULUS // 2 + 1) if gcd(a, MODULUS) == 1}
    verify_tight_walks(dual_weights(magnitudes))
