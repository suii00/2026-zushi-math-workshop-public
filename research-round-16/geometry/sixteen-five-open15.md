# Two selected triple sides and the remaining transverse supports

For sixteen retained original points and five of eight additions on a line L, let the three exterior points be noncollinear. If a choice of rotation witnesses uses at least two lines other than L containing three additions, a determined line has absolute open-side difference at most two.

The [three-supported-sides proof](sixteen-five-triangle15.md) treats three selected triple sides and also two such sides when their triangle's third side is a two-new witness for a hard old pivot. Here the selected triple sides are a and b, meeting at exterior point Z, and all other non-axial witnesses for hard pivots are transversals. A transversal contains one exterior and one axial addition and at least three retained old points. The third exterior side may still contain an accidental axial addition or witness an exterior point; the proof imposes conditions only where a hard witness has been assigned.

Each of a and b contains at least two retained points, so ranges over the 153 original determined lines. Their intersection Z must be fresh and finite. Write X for the other exterior point on a and Y for the other on b. Assign each chosen transversal to one of Z, X, and Y. Those assigned to Z are selected from the rich lines through that point other than a and b. Any nonempty assignment at X fixes X as the fresh intersection of a with all its assigned transversals. If the assignment is empty X may move on a. The same construction applies to Y and b. Fixed X and Y must not be on each other's assigned transversals, because these lines have exactly two new points.

L can witness at most three hard points. The union of the hard masks on each three-new or two-new line contains at most two hard points. As there are at least ten hard points, at least two transversals are needed. Each exterior point lies on a or b, so the exceptional origin, if exterior, is already on one of the three central rich lines as an original determined line through it. Therefore every exterior has at most two rich incidences apart from the triple sides. At most six transversals are possible. Enumeration gives the following complete set of possible attachment templates.

| Chosen transversals | Unfixed exterior points | Templates |
|---:|---:|---:|
| 2 | 0 | 1,285,341 |
| 2 | 1 | 2,913 |
| 3 | 0 | 23,112 |
| 4 | 0 | 42 |

For every template and deletion, remove the union of all hard masks available to the chosen triple sides and transversals. At most three hard points may remain. If at least two remain, their original join determines L and the same five-addition interleaving on L must cover all remaining hard points. Every active line must have a finite fresh intersection with L. These modest tests are accelerated by a C++17 loop. A remaining mask of size zero or one is also sent to the sparse-carrier check, and all original determined carriers through that mask are tested separately.

For L with at most one retained point, 12,184 three-arm and 50 four-arm templates survive. In each all three exterior additions are fixed. The same [joint rotation mask check](sixteen-five-triangle15.md) on the two mandatory triple sides and all other optional rich lines excludes every template; the two endpoints of L can supply at most two missing pivots together.

For L with at least two retained points, its intersections with a, b and each chosen transversal fix axial points. A selected side must have exactly three additions and a selected transversal exactly two. The located hard-pivot bound accounts for the actual order of all fixed points and the carriers of all remaining points. Among 274,619 layouts, just 26 survive. Each has two transversals, all three exterior points fixed and a single free axial point. Every one fails the determined-line bound or exact one-point sweep over the entire real carrier.

Run from the repository root

```sh
python3 -B research-round-16/geometry/sixteen_five_open15.py
```

This compiles `five_open_filter15.cpp` in a temporary directory, generates all inputs anew from the original coordinates, and rechecks the surviving template and deletion indices in Python. The output is in `sixteen-five-open.log`.
