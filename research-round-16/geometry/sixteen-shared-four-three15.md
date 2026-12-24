# Two shared four-point lines and three selected triple lines

Keep sixteen of the original points and add eight. Suppose four additions lie on U and four on V, with one common addition X. Write P for the eighth addition, outside both. If three lines through P and a point exclusive to each of U and V are selected rotation witnesses, some determined line of the resulting set has absolute open-side difference at most two. The two four-point carriers are arbitrary real lines.

Call the three selected lines the rays, treating each as a whole affine line. Each must contain at least two retained points. The rays are distinct and pass through the finite fresh P. Among the 153 original determined lines there are 97 finite fresh intersections of multiplicity three and three of multiplicity four, giving 109 unordered triples. Each ray meets U and V in one exclusive new point. Thus for a chosen pair of carriers all eight additions are determined by intersections.

Every other witness for a hard old pivot needs two additions and at least three retained points. Apart from U, V and the rays, its only possibilities are PX or a rich line joining an exclusive U point on one ray to an exclusive V point on a different ray. Call the latter an ordinary arm. Only hard witnesses are assigned in this enumeration; additional incidences and witnesses for new pivots may also occur.

If two ordinary arms have four distinct endpoints, each arm's two endpoints must be its intersections with two distinct rays. Testing the assignments of rays to each rich arm therefore fixes U by its two points and V by its two. Keep only valid finite fresh and distinct additions. This gives 28,119 layouts over the 109 ray triples, with duplicate axes removed within each triple. For each layout, a bit vector tests all 6,783 rotational representatives of the five original deletions. Each original line with at least two retained points must have signed count of absolute value at least three after adding the eight. The 65,556 surviving layout/deletion pairs each fail on another determined line. The checker uses exact determinants throughout.

Otherwise the ordinary arms, regarded as edges between the three exclusive U points and the three exclusive V points, form a star. Indeed two edges with a common left endpoint have distinct right endpoints, forcing any third edge meeting both to have the same left endpoint. A fresh point lies on at most two original rich lines except the origin. If an exclusive point is the origin, its selected ray is an original determined line through that origin and already uses one of the three available rich lines. Consequently such a star has at most two ordinary arms.

For each ray triple and deletion, assign zero, one or two ordinary arms, labelling the axes so that the shared endpoint of a two-arm star is on U; also allow PX among the original rich lines through P other than the selected rays. The ray intersections fix the appropriate ordinary arm endpoints. Remove from the hard set all old pivots in the union of possible three-new masks on the rays and two-new masks on the assigned arms. Any still uncovered must lie on U or V. Enumerating four-new interleavings bounds each axis by three hard pivots; if it has at most one retained point the same bound is immediate. Partition the uncovered set accordingly. For each axis, its assigned old pivots and forced arm endpoints must be collinear. Two such points determine the axis.

This check leaves 6,974 templates, all with zero or one ordinary arm and without PX as a hard witness. There are 14,403 valid fixed-carrier assignments. Every placement fails directly. In every remaining assignment one axis is fixed and the other varies through one known point Q. For this pencil, each unfixed addition is the intersection of the moving axis with a fixed ray or the fixed four-point axis. A carrier through Q contributes Q itself: a collision with an original point or coincidence of two required additions invalidates the pencil. This excludes 292 assignments. The other 154 all fail even the first twelve original determined lines tested.

The pencil checker includes every real direction. In an affine slope chart each moving intersection contributes the sign of a ratio of affine linear functions of the slope to each tested fixed line. Numerator zeros and denominator poles split the slope line into exact rational cells, retaining the zeros themselves and testing the vertical direction separately. Consequently failure cannot be avoided by placing an addition at an exceptional slope.

Run from the repository root

```sh
python3 -B research-round-16/geometry/sixteen_shared_four_three15.py
```

The full counts are in `sixteen-shared-four-three.log`. The one- and two-selected-triple situations require separate arguments.
