"""Finite checks for the four-corner necessary condition; exact arithmetic."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement


def pair_differences(vertices):
    sums = sorted({(x+u,y+v) for (x,y),(u,v) in combinations_with_replacement(vertices,2)})
    return {(u-x,v-y) for (x,y),(u,v) in combinations(sums,2)}


def twice_area(vertices):
    return abs(sum(x*v-y*u for (x,y),(u,v) in zip(vertices, vertices[1:]+vertices[:1])))


def main():
    # Akiyama-Nara model, in the oblique basis of the two 60-degree unit vectors.
    hexagon = [(Fraction(x,4),Fraction(y,4)) for x,y in
               [(-2,1),(2,-1),(6,1),(6,3),(2,5),(-2,3)]]
    candidates = pair_differences(hexagon)
    periods = sorted(v for v in candidates if all(q.denominator == 1 and q.numerator % 2 == 0 for q in v))
    assert twice_area(hexagon) == 4 and len(periods) > 0
    print('known regular-tetrahedron hexagon in unit oblique basis; four-corner periods in 2Λ:', periods)
    # At rational Cartesian vertices, squared lengths q and area A are rational.
    # A candidate period requires 3 q^2 = 16 A^2 N^2, for N a positive integer.
    polygon = [(0,0),(3,0),(3,1),(2,1),(2,2),(0,2)]
    a2 = twice_area(polygon)
    norms = {x*x+y*y for x,y in pair_differences(polygon)}
    # 4 A^2 N^2 = 3 q^2 / 4, so our bound below contains every feasible N.
    assert all(3*q*q != 4*a2*a2*n*n for q in norms for n in range(1,2*max(norms)+1))
    print('nonconvex rational example, area', Fraction(a2,2), ': excluded all',len(norms),'squared candidate lengths')


if __name__ == '__main__':
    main()
