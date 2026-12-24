# Six collinear additions require another selected line with three additions

Keep fifteen original points, put six additions on L and three outside L. If all determined lines have open-side difference at least three, every choice of rotation witnesses must use a line other than L carrying at least three additions. The three exterior points may have arbitrary real coordinates. When those three are collinear, the stronger upper bound two has already been established without any restriction on the witnesses. [Collinear exteriors](fifteen-six-three15.md)

## At most one exterior at a rich-line crossing

Suppose the other selected lines have at most two additions each. The origin cannot be exterior: its witness would have to be a central rich line with three retained points enclosing the origin and at most two additions. A five-point line can serve just its endpoints. Every exterior must rotate on a rich line, and the three exteriors have a total of at most four rich incidences.

If their incident rich lines are all distinct between different exterior points, the zero-hub and single-hub computations already prove the claim. They use only each exterior's incident lines, with the unique double incidence fixed at its crossing, and never require collinearity of the exteriors. [Individual incidence and rotation bounds](fifteen-six-three15.md)

If a rich line passes through two exterior points, the three exterior points together belong to at most three distinct rich lines. Every hard pivot outside L needs one of these lines with two additions. There are at least nine hard pivots and L can serve at most three. Thus there are exactly nine hard pivots, all three rich lines serve two apiece with disjoint assignments, and they must together serve all three exterior points. Enumerating the two-addition interleavings on the three lines shows that whenever their three two-element hard masks are disjoint, the sum of eligible new positions is at most two. This excludes the shared-incidence case independently of the location of L. [Verifier](fifteen_six_low_degree15.py) · [Replay](fifteen-six-low-degree.log)

Run from the repository root

```sh
python3.12 -B research-round-16/geometry/fifteen_six_low_degree15.py
```

## All three exteriors at rich-line crossings

The origin is again impossible. The other 75 crossings give 67,525 unordered triples of exterior points. Every hard-pivot support other than L is a rich line through one or two of them, and has exactly two additions. If it contains one exterior, its other addition is its intersection with L. If it contains two, it already has both additions. There are at least three such supports, since L can serve at most three hard pivots and each other support at most two. For each triple, select every possible subset of at least three of its incident rich lines. Retain a deletion only if every selected line can witness some hard pivot and at most three hard pivots still require L.

For an original secant L through those uncovered old points, calculate each required fresh intersection and repeat the hard-pivot rank checks with only the remaining axial points free. No layout passed the fixed-line sign and exact one-carrier insertion checks. For a nonoriginal L at most one hard old pivot can be uncovered. Enumerate the old and fresh point orders on each incident rich line, allowing at most two additions on a selected line, and require all three exterior pivots plus enough of the six axial pivots to have witnesses off L. Exactly two deletion/templates survive. In each the uncovered hard pivot has index 14. It lies on both selected lines 73 and 98; each has just one exterior, so each must meet L at a fresh point. Since L passes through this old point, both intersections are already old. This excludes every direction of L. [Verifier](fifteen_six_three_hubs15.py) · [Replay](fifteen-six-three-hubs.log)

```sh
python3.12 -B research-round-16/geometry/fifteen_six_three_hubs15.py
```

## Exactly two exterior rich-line crossings

Choose two of the 75 noncentral crossings and one of the 18 rich lines R for the remaining exterior Q. By hypothesis R is the only rich line through Q. Thus the number of exterior points on each potential support is known before locating Q. Choose at least three hard-pivot supports, each with one or two exterior points, and apply the old rotation test using the two fixed exteriors.

When L is an original secant, each selected line with exactly one exterior forces its intersection with L to be an axial addition. Locate these points. Keep Q free on R and the remaining axial additions free on L. Testing the ranks on the hard supports and L, followed by simultaneous sign constraints on all fixed secants, leaves 48 deletion/layouts. Cut R at the original rich lines, original points on R, L, and the known axial points on R. Include eligible cut points as well as the open intervals. Each resulting cell fixes Q's side relative to every rich line and L. It also fixes Q's order on R among original points, exterior points, and the possible axial point at R's intersection with L. For each rich line incident to an exterior, the optional remaining axial point is its unique intersection with L. Use the exact order on that line to identify exterior pivots while requiring each selected hard support to witness an old hard pivot. Of the 616 exterior cells, none can witness all three exteriors and satisfy the necessary old and axial-line conditions.

For a nonoriginal L at most one hard old pivot can remain uncovered. The 51,237 initial templates include 14,090 where that old pivot lies on a selected support with precisely one exterior. The required fresh intersection at that pivot is impossible. For each other template use the cells cut on R by its intersections with the rich lines and by the original points on R. These cuts fix Q's rank on R and all exterior signs relative to rich lines. Run the joint old, exterior and axial rotation test, allowing each selected rich line at most two additions. All 478,236 cells fail. The tests therefore cover both the free exterior's continuous position and every real direction of L. [Verifier](fifteen_six_two_hubs15.py) · [Replay](fifteen-six-two-hubs.log)

```sh
python3.12 -B research-round-16/geometry/fifteen_six_two_hubs15.py
```
