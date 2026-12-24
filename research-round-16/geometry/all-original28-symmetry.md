# A symmetry obstruction for 28 points containing all of Table 3

If a 28-point set contains all 21 original Table 3 points and has minimum side difference at least two, it has no nontrivial Euclidean symmetry. The proof combines exact overlap counts for the original set with a two-parameter sweep of the order-three case. The normalized rational coordinates use the metric $3x^2+y^2$ of the original realization. [Original coordinates](https://arxiv.org/html/2506.00224v1#A3) · [Exact verifier](all_original28_symmetric15.py) · [Replay](all-original28-symmetry.log)

## Which Euclidean symmetries can survive

If an isometry $g$ preserves an extension, both the original set $A$ and its image $g(A)$ are subsets of the 28 points. Their overlap is at least 14. The exact coordinates give maximum original overlaps of five under a nonzero translation, five under a half-turn and nine under a reflection. For translations and half-turns it suffices to count ordered differences and sums of old points. For reflections with overlap at least 14, some old point is exchanged with a different old point, since at most five original points lie on a line. Its pair determines the perpendicular bisector, so checking all old pairs covers every possible reflection.

If a finite set of 28 points has a rotational symmetry of order $k>1$, the off-center orbits have size $k$. Thus $k$ divides 28 or 27, according as the center is absent or present. It has a power of order two, three, or seven. Half-turns are excluded by the overlap count. An order-three rotation about any center differs from the original order-three rotation about the origin, or its inverse, by a translation. The original set is invariant under these centered rotations. The translation count therefore forces the center to be the original origin.

For order seven, take two original points whose images are original points, using the overlap bound. Their displacement vector and its rotated image have rational scalar product and squared norm in the original metric. Their quotient would give a rational value of $\cos(2\pi/7)$. If $z=\exp(2\pi i/7)$, the relation $1+z+\cdots+z^6=0$ gives $x^3+x^2-2x-1=0$ for $x=z+z^{-1}$. This monic integer polynomial has no rational root, which excludes order seven.

## Order three about the original origin

There must be seven additions, namely the origin and two orbits of length three. The rotating-line witness at the origin needs an axial ray difference at least three. A radial line contains at most one point from each new orbit and, from the original coordinates, contains either zero, one, or three original points. In the three-point case there are two old points on one ray and one on the other. To reach axial difference at least three, both orbits must therefore meet the same old ray that already has the larger count on its line. There are five such rays up to the given rotation. The problem reduces to two positive, different radii on one ray, followed by rotating the two points by $120^\circ$ and $240^\circ$.

A radial line of this form receives one point from each orbit on the line and one point from each orbit on either side. Thus its old side difference is unchanged. In the only case where a radial witness for the origin is possible, its axial ray difference is three and its side difference must be two. A nonradial line cannot contain new points on all three positive rays, since the triangle formed by one point on each ray contains the origin in its interior. Therefore a nonradial witness for an orbital addition has at most two additions and needs at least two originals. Its position on its ray must be an intersection with an old determined line.

Partition each positive radius at every time a point of its orbit meets an old determined line. The signs against all original lines are constant on each radius cell. Check those signs for pairs of radius cells, and check that every orbital addition with radius in an open cell can use its radial line, since a nonradial witness would require a cut. The counts are

| Old ray representative | Radius cells | Pairs passing all original lines | Pairs after the radial-pivot test |
| --- | ---: | ---: | ---: |
| $(-35,13)$ | 148 | 25 | 0 |
| $(-7,11)$ | 130 | 0 | 0 |
| $(-3,1)$ | 130 | 48 | 0 |
| $(-2,1)$ | 150 | 3,666 | 0 |
| $(-1,1)$ | 119 | 401 | 92 |

Write each moving point on a ray $v$ in homogeneous coordinates as $(v_x,v_y,1/t)$ or $(v_x,v_y,1/u)$, according to its radius. Each triple determinant is affine linear in the reciprocal radii, since only the third coordinate of a point varies. For each remaining cell pair, score all constant signs and bound the contributions with signs that can vary. Every one of the 92 pairs has a determined line whose difference is at most one throughout the pair. The calculation allows signs independently for this last necessary test, so there is no need to solve the remaining joint arrangement in these cases.

```sh
python3 -B research-round-16/geometry/all_original28_symmetric15.py
```
