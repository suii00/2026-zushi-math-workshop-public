# Five and four additions on shared axes

Retain sixteen of the original points of problem 15 and add eight distinct points outside the original set. Suppose exactly five additions are on a line \(L\) and four on another line \(M\), with one addition belonging to both lines. For every deletion and all real placements of the additions, the resulting set has a determined line with absolute open-side difference at most two.

This note verifies the case where both axes contain at least two retained points. The other placements are covered by the two companion checks. [Both axes with at most one retained point](sixteen-five-four-sparse15.md) · [One axis of each kind](sixteen-five-four-mixed-axes15.md) · [Complete replay](sixteen-five-four-shared.log)

Assume all determined lines have difference at least three. In a half-turn about a point, the signed open-side counts of the other 23 points are odd between events, so they change sign at a determined line. At an event write \(D\) for the signed off-line count and \(T\) for the difference of the two on-line ray counts from the turning point. The counts just before and after are \(D+T\) and \(D-T\), up to the choice of rotation direction. A rotation witness therefore needs \(|T|>|D|\ge 3\) and at least five points on its line.

The hard retained points are those for which an order and sign bound excludes every witness with at most one addition. A witness for a hard point is on an axis or passes through one of the four additions exclusive to \(L\) and one of the three additions exclusive to \(M\). There are exactly two additions on such a transversal, so it must contain at least three retained old points. Its line is among the eighteen original rich lines. Both axes occur among the 153 original determined lines, and their intersection is the shared addition. Every allowable transversal has its two endpoints fixed once the axes are chosen.

For each retained set, the verifier computes all possible axial hard-pivot masks by interleaving the ordered old points with the required number of additions. It allows every possible outside sign sum with absolute imbalance at least three. Subsets of a larger feasible mask can be discarded because the masks express an upper bound on the pivots that an axis can serve. For each transverse line, the union of its two-addition masks is an upper bound on the points it can serve. The verifier assigns uncovered pivots to transversal masks recursively, respecting the four and three exclusive slots. It may choose fewer transversals than an actual configuration uses. Actual witnesses give a branch at every recursive choice, so a template on that branch accounts for all positions it fixes and allows all positions it leaves free.

For each template, a located axial pivot bound takes into account the fixed new positions, both in ray order and in the signed counts. Every feasible latent transversal remains available in this check. For the surviving templates, each determined line through two already fixed points must be able to reach the required imbalance after adding the remaining points. For one remaining point the verifier also checks its full position space. It splits the carrier at each intersection with a line through two fixed points and tests every interval and singleton. Within an interval all orientation signs, including signs for lines through the moving point, are constant. All calculations use integer determinants and rational order comparisons.

The original order-three rotation permutes the 21 points in seven cycles of size three. Each five-deletion orbit has size three, so it suffices to test 6,783 retained sets. There are 18,240 ordered pairs of original axes with a finite common point outside the original set. The coarse hard-pivot masks leave 162,132 axis and deletion pairs. Only 131 transversal templates survive the located axial pivot bound, with zero, one, and two free positions in 4, 119, and 8 cases respectively. All fail the determined-line checks. The restricted run with both axes among the eighteen original rich lines has 156 ordered axis pairs, 954 coarse pairs and 31 located templates, each with one free position. It is also empty after the line checks.

Run from the repository root.

```sh
python3 -B research-round-16/geometry/sixteen_five_four_axes15.py
python3 -B research-round-16/geometry/sixteen_five_four_axes15.py --rich-only
```

Two retained points on each axis place this case in the finite set of original determined lines.
