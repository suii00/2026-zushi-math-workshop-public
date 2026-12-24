"""All four-vertex differences for a cut along a side face of a unit cube.
Each point (a,b,c) denotes (a+b*s,c) where s^4=12 and s>0.
"""
from itertools import product


def add(p, q):
    return tuple(x+y for x, y in zip(p, q))


def sub(p, q):
    return tuple(x-y for x, y in zip(p, q))


def determinant(p, q):
    a, b, y = p
    c, d, z = q
    return a*z-c*y, b*z-d*y


def norm(a, b, y):
    return a*a+y*y, 2*a*b, b*b


def main():
    assert 3**4 < 16*12 < 4**4  # 0 < 2s-3 < 1
    vertices = [
        (-3, 2, 0), (1, 0, 0), (1, 0, -1), (2, 0, -1), (2, 0, 0), (1, 2, 0),
        (1, 2, 1), (2, 0, 1), (2, 0, 2), (1, 0, 2), (1, 0, 1), (-3, 2, 1)
    ]
    twice_area = (0, 0)
    for p, q in zip(vertices, vertices[1:]+vertices[:1]):
        twice_area = add(twice_area, determinant(p, q))
    assert twice_area == (12, 0)
    sums = {add(p, q) for p, q in product(vertices, repeat=2)}
    differences = {sub(p, q) for p, q in product(sums, repeat=2)}
    # Relax the triangular norm H to any positive integer.
    candidates = {w for w in differences if norm(*w)[:2] == (0, 0)
                  and w[1] != 0 and w[1]**2 % 4 == 0}
    assert sub(vertices[6], vertices[10]) == (0, 2, 0) in candidates
    hits = []
    for w, z in product(candidates, differences):
        a, b = determinant(w, z)
        if not b and a and a % 12 == 0:
            hits.append((w, z))
    print("area 6, vertices", len(vertices), "distinct four-term differences", len(differences))
    print("length candidates", sorted(candidates), "determinant matches", len(hits))
    assert not hits


if __name__ == "__main__":
    main()
