# Three hard pair lines for two shared four-new lines

Retain sixteen of the twenty-one original points and add eight fresh points. Suppose four additions lie on each of U and V, sharing X, with the last addition P on neither. Let two selected three-new rotation lines through P meet each axis at two distinct exclusive points. If three other selected lines each have exactly two additions, avoid P, and serve a hard original pivot, then a determined line has absolute open-side difference at most two. The result also permits an additional two-new hard support through P.

Each of the three two-new lines must join an exclusive U point to an exclusive V point, since any other pair away from P already determines an axis. Each contains at least three retained points. At least one four-new line must be selected and therefore contain a retained original point. Name it U. When both carriers already pass through pairs of original points, the conclusion is known. [Four-new witness requirement](sixteen-five-slim15.md) · [Two original carriers](sixteen-shared-four-carriers15.md)

On each axis there are three exclusive slots. The first two lie on the selected triple lines, and the third has no ray constraint. Assign each ordinary hard support to one slot on each axis. Each axis has an anchor which is a fresh intersection of two original lines. Indeed, an arm in one of the first two slots meets its selected ray there, and if all arms use the third slot, two arms meet there. Hence U joins an original point to a finite fresh intersection on an arm. For each such U and its two rays, enumerate the assignments on V. Two distinct anchors determine V. One anchor Q leaves V in a pencil through Q. In every surviving pencil template, the three exclusive points on U are fixed and all exclusive points on V other than Q are intersections with known carriers. The intersection X lies on U as well.

Cut this pencil at vertical and pole directions, at directions to fixed points and to the intersections of fixed carriers, and whenever a moving intersection lies on a line joining two fixed points. All fixed points include the original twenty-one and the located additions. Any triple of moving intersections is collinear on V. Orientations of two moving intersections and one fixed point depend only on their order and on the side of V containing that fixed point. Thus these events and one sample in each open interval preserve every determinant sign, including all exceptional collinearities.

For each fixed placement or sample, test the 6,783 deletion orbits. On every mandatory two-new line an actual hard old pivot must have ray imbalance larger than a possible absolute open-side imbalance of at least three. Its fresh-point ranks are known. Require a possible rotation on each selected triple line and, if no other rich original line passes through P, a possible rotation at P on a selected triple. Test the open-side differences of all determined original lines. The shared checker applies these restrictions by intersecting deletion bit sets. For a remaining single free point on a fixed carrier, test every singleton and open interval induced on that carrier by lines through the original and located points, whenever a base secant has not already excluded every completion.

There are 656,361 full fixed placements, 78 fixed-axis placements with one unlocated point, and 324 pencils with 277,000 sample placements. Among the fixed cases, 118 full and 48 one-free deletion/placement pairs pass the original-line tests. None passes the determined-line test. No pencil sample passes the original-line tests.

Run from the repository root

```sh
python3 -B research-round-16/geometry/sixteen_shared_four_three_arms15.py
```

[Replay output](sixteen-shared-four-three-arms.log) · [Shared deletion and pencil checker](shared_four_placements15.py)
