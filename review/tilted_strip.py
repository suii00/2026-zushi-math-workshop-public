"""Check the cube strip with two translated broken-line cuts. No dependencies.

Coordinates (a,b,y) stand for ((a+b*s)/4, y/4), where s=12**(1/4)>0.
The width-4 strip has endpoints at x=2s-3 and x=2s+1.  Use bump=1
to move the midpoint of each vertical cut a quarter unit to the right.
"""
from itertools import product


def det(u, v):
    """Return the rational and s coefficients of 16 times the determinant."""
    a, b, y = u
    c, d, z = v
    return a*z - c*y, b*z - d*y


def differences(points):
    return {(a-c, b-d, y-z) for (a, b, y), (c, d, z) in product(points, repeat=2)}


def check(bump, expected):
    # 3/2 < s < 15/8 ensures 0 < 2s-3 < 3/4.
    assert 12*2**4 > 3**4 and 12*8**4 < 15**4
    vertices = [
        (-12, 8, 0), (4, 0, 0), (4, 0, -4), (8, 0, -4), (8, 0, 0), (4, 8, 0),
        (4, 8, 4), (8, 0, 4), (8, 0, 8), (4, 0, 8), (4, 0, 4), (-12, 8, 4),
    ]
    if bump:
        vertices.insert(6, (5, 8, 2))
        vertices.append((-11, 8, 2))
    terms = [det(v, w) for v, w in zip(vertices, vertices[1:] + vertices[:1])]
    assert tuple(map(sum, zip(*terms))) == (16*12, 0)
    diffs = differences(vertices)
    assert (0, 8, 0) in diffs
    four = differences(diffs)
    assert len(four) == expected
    # 1,s,s^2 are independent. A squared length of 4*s^2*H forces
    # a=y=0 and b^2=64H. H=1 and H=4 are triangular lattice norms.
    lengths = {p for p in four if p[0] == p[2] == 0 and p[1] and p[1]**2 % 64 == 0}
    assert lengths == {(0, b, 0) for b in (-16, -8, 8, 16)}
    for w, z in product(lengths, four):
        a, b = det(w, z)
        assert b or not a or a % (16*12)
    print("vertices", len(vertices), "four-term differences", len(four),
          "length candidates", len(lengths), "determinant matches 0")


if __name__ == "__main__":
    check(False, 523)
    check(True, 1367)
