# Five additions on one line and the three exterior additions on another

Let L contain exactly five of the eight additions to a retained sixteen-point subset of the original twenty-one points in problem 15. Suppose the three remaining additions are collinear on M, and no addition on L belongs to M. Then a line determined by the resulting twenty-four points has absolute open-side difference at most two, for every real placement and every deletion. In the related case where M also contains a new point on L, its four additions share a point with the five on L.

Suppose all determined lines have difference at least three. Choose a rotation witness at each point, as in the [five-point carrier proof](sixteen-five-outer15.md). Off L and M each line contains at most two new points, one on each carrier. If M is unselected, the five-point carrier proof already gives a contradiction. Otherwise M must contain at least five points altogether, hence at least two retained points. It is one of the 153 lines determined by original pairs.

Let h count hard retained pivots, those unable to rotate on any line with zero or one addition. The proof enumerates all interleavings of the retained order on M with three fresh positions. Allowing all signs of the other new points shows that M can cover at most two hard pivots simultaneously for any deletion. The corresponding bounds on L and on a two-new transversal are three and two. Every transversal chosen to serve a hard pivot contains at least three retained points and lies on an original rich line. Each exterior point lies on at most two rich lines other than M. The only triple concurrence away from the original points is the origin, and every original determined line through it is itself one of the three concurrent rich lines. Thus if N such transversal witnesses are chosen, N≤6 and h≤5+2N. Since h≥10, at least three are needed.

For each of the 6,783 five-deletion orbits, choose 3–6 rich transversals with nonempty hard masks. Choose M among the 153 original lines with at least two retained points. Every chosen transversal must meet M at a fresh finite point, and these intersections can occupy at most three distinct exterior positions. For each possible simultaneous hard mask on M, retain the hard points outside the union of that mask and the transversal masks. These must be covered on L.

If L contains at least two retained points, enumerate every such original determined line through the remaining hard points. Each transversal fixes its intersection with L as an additional fresh point, different from all M hits. The 18,239 layouts in this step include all real configurations. The refined pivot masks use the actual fixed coordinates and the lines of motion of the remaining points. They leave 154 layouts. The counts are given in the table.

| Transversals | Unfixed additions on L | Unfixed on M | Layouts | After checking pivot locations |
|---:|---:|---:|---:|---:|
| 3 | 2 | 0 | 16,624 | 118 |
| 3 | 2 | 1 | 138 | 12 |
| 3 | 3 | 0 | 116 | 16 |
| 4 | 1 | 0 | 1,361 | 8 |

The fixed-point imbalance bound, the one-carrier sweep, or the simultaneous base-line test on the two motion carriers excludes all 154. These are the exact same real-placement tests used in the five-point carrier proof.

If L contains at most one retained point, it can support at most two pivots in total: only the endpoints among five or six points can have ray difference greater than three. At most one hard pivot can be left over. This leaves 399 templates with four transversals. In every one, the three exterior points are already fixed by those transversals. On M their exact ordering among the retained points is known. For each other rich line all three exterior points also have known positions or sides. An intersection with L is mandatory on the four transversals and optional on the other rich lines. Insert this one possible axial point into every gap of the fixed on-line order, then bound the off-line difference by permitting each remaining axial point either sign. This gives a hard mask, an exterior mask and an indicator for an axial pivot. A dynamic program unions the first two masks over all lines and maximizes the sum of the third. A real placement requires all three exterior pivots covered, at most one hard pivot still missing, and at least three axial pivots off L plus one more when a hard pivot is missing. Each of the 399 templates fails this necessary condition.

Run the checker from the repository root

```sh
python3 -B research-round-16/geometry/sixteen_five_three_axes15.py
```

Its output is in `sixteen-five-three-axes.log`. The proof is an exact finite computation with integer homogeneous coordinates, rational order comparisons, and the rotation lemma.
