# No real one-for-two repair of the 27-point Table 3 extension

Write the six additions of the existing 27-point example as $P,Q,R,U,V,W$. No 28-point set of minimum difference two contains all 21 original points and any five of these six additions. The two other points may be anywhere in the real plane. This constrains one way to repair the existing example. [Six existing additions and exact minimum](SharpWitness20.lean) · [Verifier](all_original28_frame15.py) · [Replay](all-original28-frame.log)

Even adding a single point to the fixed 27-point example is impossible. In primitive homogeneous coordinates, three lines of difference two, oriented toward the side with more points, are $(-1,-1,0)$, $(21,-4,-8)$ and $(-1,1,0)$. A new point would have to lie in the intersection of their three closed heavier half-planes. Their positive linear combination with weights $17,2,25$ is the constant equation $-16$, so the intersection is empty.

## Two replacements after one deletion

Fix the 26 points consisting of the originals and five named additions. At a new point in an even 28-point construction, a rotating line has opposite nonzero differences in two directions separated by a half-turn. A line witnessing the sign change has more than two excess points on one axial ray, so it contains at least four points. At most two are replacements. Each replacement therefore lies on a line determined by the fixed 26 points.

Partition each such support at its intersections with all other fixed determined lines. Points, open intervals and rays all appear, and the arithmetic uses rational representatives. The signs of a new point against all fixed lines are constant in each cell. The signs of the fixed points against a line from the new point to any fixed point are also constant in each cell, because a change occurs on a line through two fixed points. A fixed line of difference one requires each replacement to lie on its heavier closed half-plane. A line from a replacement to a fixed point whose fixed difference is zero would have final difference at most one. After these two necessary tests, check the contributions from the two cells to every fixed line of difference at most three. Larger fixed differences remain at least two.

| Omitted addition | Single-point cells | Pairs passing all fixed-line tests | Pairs with no immediate contradiction in individual mixed signs |
| --- | ---: | ---: | ---: |
| $P$ | 5,045 | 0 | 0 |
| $Q$ | 5,600 | 0 | 0 |
| $R$ | 4,961 | 0 | 0 |
| $U$ | 7,424 | 996 | 40 |
| $V$ | 7,820 | 1,026 | 40 |
| $W$ | 7,992 | 996 | 40 |

## Joint signs of the two replacements

For a compatible pair of cells, let $(p,q)$ be the replacements and $r$ range over the fixed 26 points. The sign of $\det(p,q,r)$ supplies the two mixed-line updates with opposite signs. Its sum over $r$ is the difference on the line through the two replacements. The allowed signs must occur jointly and yield a total of absolute value at least two.

If either cell is a singleton, or the carriers are parallel, these determinants are affine in the remaining parameters. Otherwise use the intersection of the two carriers as origin and use the carriers as the coordinate axes. Write $p=(x,0)$, $q=(0,y)$ and $r=(a,b)$ in these coordinates. Their determinant is proportional to $xy-xb-ya$. On each open cell the signs of $x,y$ are fixed, since the intersection of the carriers is a cut. Reciprocal parameters therefore make each needed sign the sign of the affine form $1-a/x-b/y$, multiplied by a fixed orientation factor. The parameter domain is a product of two intervals. Vertical cuts at line intersections, followed by the exact vertical sign intervals and singleton cuts, exhaust the affine arrangement on that domain. All 120 remaining pairs of cells fail the joint test.

```sh
python3 -B research-round-16/geometry/all_original28_frame15.py
```
