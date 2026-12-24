# Six collinear additions and three exterior additions on an original secant

Retain any fifteen original Table 3 points and add nine fresh points. Suppose exactly six additions lie on L and the three outside L lie on a line M through two of the original twenty-one points. Then some determined line has absolute open-half-plane difference at most two. M may also contain one of the six points on L, and the original points determining M may have been deleted. If M carries just the three exterior additions and is chosen as a rotation witness, it must have at least two retained points, so this covers every such choice.

Let a hard old pivot be one with no possible witness using at most one addition. There are at least nine, each original line contains at most three, and a witness with two additions can serve at most two. Outside L and M, a witness serving a hard pivot must join an exterior point to one axial point and contain at least three retained points. Select these rich transversals. At least two are needed, since L and M together contain at most six hard old points. At most six are possible: each exterior point lies on at most two rich lines other than M. This includes the origin because any original secant through the origin is itself one of its three central rich lines. [Capacity and concurrence checks](fifteen-many-collinear15.md)

Choose M from the 153 original secants and choose two to six rich transversals. All their intersections on M must be finite fresh points occupying at most the three exterior slots. For each of the 18,102 deletion orbits, bound the eligible old pivot masks on these lines and M using the known exterior points, allowing every order of the other on-line additions and every possible assignment of the rest to the two sides. At least one hard pivot must be possible on every chosen transversal. M has no such requirement. Discard any state leaving more than three uncovered old pivots for L.

For an original L choose every original secant through the uncovered pivots, including every secant when the mask is empty. Each transversal fixes one axial point. If M has four additions, also fix X at its intersection with L. The remaining degrees of freedom are additions on the two fixed carriers. Recompute the old pivot masks using known sides, ranks and lines of motion, then test the remaining fixed-point inequalities, exact single-carrier insertion, or joint base-line sign conditions for motion on both carriers. The original-axis cases have the following deletion/layout counts.

| Additions on M | Located layouts | Pass old pivot masks | Pass final test |
|---|---:|---:|---:|
| 3 | 19,458 | 1,924 | 0 |
| 4 | 19,792 | 423 | 0 |

For nonoriginal L there can be at most one uncovered old pivot. The exterior points are then all located or just one remains free on M. In the latter case cut M at every line through two original or already located exterior points and test its singleton, interval and unbounded cells. The tested quantities are the signs of the three exterior points relative to original secants and their order with the retained points on each such secant. These are constant on each cell.

For M and every other rich original line, enumerate the order of its retained and exterior points. An additional axial point is compulsory for a selected transversal, optional on the other rich lines, and on M exactly when M has four additions. The possible gaps for this point give exact orderings. Allow independent signs for the six or five remaining axial points off the line and record the eligible hard pivots, the identities of eligible exterior pivots, and whether this support could serve one axial addition. A dynamic program takes unions of the two identity masks and maximizes the sum of these axial indicators.

The line L contains at most seven points in all, so under imbalance at least three it can serve no more than four pivots. If one hard point is left to it, at least three of the six axial additions must be served elsewhere. If none is left, at least two must. All three exterior pivots must be served elsewhere. For three additions on M this test fails on 1,577 fixed-exterior deletion/templates and 18,128 samples from 88 one-free templates. For four additions on M it fails on 1,998 fixed templates and 18,128 samples from 88 one-free templates. [Verifier](fifteen_six_collinear_exteriors15.py) · [Replay](fifteen-six-collinear-exteriors.log)

Run from the repository root

```sh
python3 -B research-round-16/geometry/fifteen_six_collinear_exteriors15.py
```
